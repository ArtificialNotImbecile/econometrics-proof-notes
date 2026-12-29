"""Finite checks for Dano, Honore and Weidner (arXiv:2610.17104v2).

Run python3 check.py with NumPy. Indices in the code start at zero. This
evaluates likelihoods and equation (24) directly, without using the proof's
reduction maps. All elimination is exact modulo a prime. The general claims
are proved separately in the note.
"""
from itertools import combinations, product
from math import comb
from random import Random

import numpy as np

P = 1_000_003
assert all(P % i for i in range(2, 1001))
# Reduced products and dot products below have length at most 1024.
assert 1024 * (P-1)**2 < np.iinfo(np.int64).max


def rank(a):
    a = a.copy() % P
    r = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[r:, j])
        if not len(nz):
            continue
        i = r + nz[0]
        a[[i, r]] = a[[r, i]]
        row = a[r, j:] * pow(int(a[r, j]), -1, P) % P
        tail = a[r+1:, j:]
        tail[:] = (tail - tail[:, :1] * row) % P
        r += 1
    return r


def counts(q, t):
    m = t - 1
    ell = sum(comb(m - max(j - (q-2), 0), min(q-2, j))
              * (m-j-1) * q**(j+1) for j in range(m-1))
    r = sum(comb(m, j) * q**j * (q-j) for j in range(min(m, q-1)+1))
    assert r + ell == q**t
    return ell, r


def check(q, t, design='standard'):
    n = q**t
    assert n <= 1024
    ell, r = counts(q, t)
    rng = Random(1733 + 101*q + t)
    y = np.array(list(product(range(q), repeat=t)), dtype=np.int64).T
    # Eq. (3) with a fixed initial state 0 and one time-varying regressor.
    w = np.array([[[pow((i+1)*(q+1)**s, k, P) for k in range(q)]
                   for i in range(q)] for s in range(t)], dtype=np.int64)
    if design == 'habit':
        # Eq. (4), g_k = 2. The price variables are free across times and choices.
        b = np.array([[rng.randrange(1, 10_000) for _ in range(q)] for _ in range(t)])
        w = b[:, None, :] * (1 + np.eye(q, dtype=np.int64))[None, :, :]
    elif design == 'constant':
        w[2] = w[1]
    assert np.all(w != 0)

    def path_weight(order):
        v = w[0, 0, y[order[0]]].copy()
        for a, b in zip(order, order[1:]):
            v = v * w[a+1, y[a], y[b]] % P
        return v

    base = path_weight(tuple(range(t)))
    invbase = np.array([pow(int(x), -1, P) for x in base], dtype=np.int64)
    # Use the two generation orders exactly as in footnote 5 of the paper.
    rows = []
    for j in range(t-2):
        for prefix in combinations(range(t-1), j):
            nfixed = max(0, j - (q-2))
            if prefix[:nfixed] != tuple(range(nfixed)):
                continue
            a, *choices = [s for s in range(t-1) if s not in prefix]
            for b in choices:
                tail = tuple(s for s in choices if s != b) + (t-1,)
                x1 = path_weight(prefix + (a,b) + tail) * invbase % P
                x2 = path_weight(prefix + (b,a) + tail) * invbase % P
                for labels in product(range(q), repeat=j):
                    mask = np.ones(n, dtype=bool)
                    for u, z in zip(prefix, labels):
                        mask &= (y[u] == z)
                    for k in range(q):
                        rows.append(mask * ((y[a] == k)*x1 - (y[b] == k)*x2) % P)
    M = np.array(rows, dtype=np.int64).reshape(ell, n)

    # Evaluate the true likelihood, with independent positive choices of eta.
    likelihoods = []
    while len(likelihoods) < r+4:
        eta = np.array([1]+[rng.randrange(1,P) for _ in range(q-1)], dtype=np.int64)
        den = w @ eta % P
        if not den.all():
            continue
        a = base.copy()
        for s in range(t):
            invden = np.array([pow(int(v), -1, P) for v in den[s]], dtype=np.int64)
            a = a * eta[y[s]] % P
            a = a * invden[y[s-1] if s else 0] % P
        assert int(a.sum()) % P == 1
        likelihoods.append(a)
    L = np.stack(likelihoods)
    assert not np.any((M @ L.T) % P)
    mr, lr = rank(M), rank(L)
    if design == 'constant':
        assert q == t == 3 and lr <= 18
        print(f'Constant transition example, Q=T=3. Sampled likelihood rank {lr}, upper bound 18.')
        return
    assert (mr, lr) == (ell, r), (q,t,ell,r,mr,lr)
    print(f'{q:2} {t:2} {n:6} {len(likelihoods):7} {mr:9} {lr:13}  yes', flush=True)


if __name__ == '__main__':
    for q, t in product(range(2, 42), range(2, 42)):
        counts(q, t)
    print(f'Formula (25) agrees for 1600 pairs. Matrix tests modulo {P}.')
    print(' Q  T  paths samples  rank(24)  rank(likeli.)  orthogonal')
    for case in ((2, 7), (3, 3), (3, 4), (3, 5), (3, 6),
                 (4, 3), (4, 4), (4, 5), (5, 4)):
        check(*case)
    print('Additional checks of equation (4):')
    for case in ((3,3), (3,5), (4,4), (5,4)):
        check(*case, design='habit')
    check(3,3,design='constant')
