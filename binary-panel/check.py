"""Recompute the three-period witness from all ordered binary paths."""
from fractions import Fraction as F
from itertools import product
from math import prod

D = 41884458639278451
A = [(F(1, 8), 15051579552705696), (F(1, 5), 21139589192308860),
     (F(6), 5693289894263895)]
B = [(F(1, 8), 28369928795511842), (F(1, 5), 1422912208477274),
     (F(1, 2), 7559342233948505), (F(10), 4532275401340830)]


def link_at_log(x):
    return (x + 2*x*x) / (1 + 2*x + 2*x*x)


def distribution(atoms, multiplier, design):
    assert sum(w for x, w in atoms) == D
    assert all(w > 0 and x > 0 for x, w in atoms)
    ans = {}
    for path in product((0, 1), repeat=len(design)):
        def p(x):
            success = [link_at_log(x * multiplier**i) for i in design]
            return prod(u if y else 1-u for u, y in zip(success, path))
        ans[path] = sum(F(w, D) * p(x) for x, w in atoms)
    assert sum(ans.values()) == 1
    return ans


if __name__ == "__main__":
    r, s = F(7, 23), F(4, 13)
    assert r != s
    for design in ((0, 0, 1), (0, 0, 1, 1)):
        left = distribution(A, r, design)
        right = distribution(B, s, design)
        count = sum(p == right[y] for y, p in left.items())
        print(f"{design}: {count}/{len(left)} equal probabilities")
        assert (left == right) == (len(design) == 3)
