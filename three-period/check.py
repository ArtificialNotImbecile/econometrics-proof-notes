"""Exact tests of the observable contrast, independent of the Lean code.

All slopes, sites and log intercepts are evaluated in a common exponential
base, so the eight cell probabilities and every score are rational numbers.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

CELLS = tuple(product((0, 1), repeat=3))


def require(condition, case):
    if not condition:
        raise AssertionError(case)


def ratio(u, p, q):
    """R_{p,q}(z) with u = exp(z), including the removable point."""
    return Q(q, p) if u == 1 else (u**q - 1) / (1 - u**(-p))


def population(p, q, scale, base, sites, slope, mixture):
    # Sites are Z = -X. Each u is exp(a-t) and the actual slope is slope*log(base).
    out = dict.fromkeys(CELLS, Q(0))
    for u, mass in mixture:
        odds = [scale * ratio(u * base**(-z * slope), p, q) for z in sites]
        probs = [g / (1 + g) for g in odds]
        for y in CELLS:
            out[y] += mass * prod(f if bit else 1-f for f, bit in zip(probs, y))
    require(sum(out.values()) == 1 and min(out.values()) > 0, out)
    return out


def score(p, q, scale, base, sites, candidate, law):
    r = [base**((p+q)*candidate*z) for z in sites]
    s = [base**(q*candidate*z) for z in sites]
    out = Q(0)
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        success = tuple(int(l == i) for l in range(3))
        failure = tuple(1-bit for bit in success)
        out += scale*r[i]*(s[j]-s[k])*law[success]
        out += (r[j]*s[k]-r[k]*s[j])*law[failure]
    return out


def main():
    point = ((Q(1), Q(1)),)
    mixed = ((Q(1, 3), Q(1, 5)), (Q(1), Q(1, 2)), (Q(5, 2), Q(3, 10)))
    designs = [(-3, -2, 2), (-1, 0, 1), (0, 1, 4), (-5, -3, -1)]
    count = 0
    for p, q in product(range(1, 6), repeat=2):
        for base, scale, sites, law, c in product(
            (Q(2), Q(5, 4)), (Q(1), Q(3, 2)), designs, (point, mixed), range(3)
        ):
            args = (p, q, scale, base, sites)
            P = population(*args, c, law)
            case = (args, law, c)
            require(score(*args, 0, P) == score(*args, c, P) == 0, case)
            for b in (c+1, c+3):
                require(score(*args, b, P) < 0, (case, b))
            if c > 0:
                require(P[1, 0, 0] > P[0, 1, 0] > P[0, 0, 1], case)
            reversed_law = population(q, p, 1/scale, base, sites, -c,
                                      [(1/u, m) for u, m in law])
            require(all(P[y] == reversed_law[tuple(1-i for i in y)] for y in CELLS), case)
            count += 1
    print(f"{count} exact path laws checked, with {2*count} strict score comparisons.")
    example = (2, 3, Q(1), Q(2), (0, 1, 3))
    law = population(*example, 1, ((Q(1), Q(1, 2)), (Q(2), Q(1, 2))))
    print("Example probabilities in binary order from 000 through 111")
    for path, probability in law.items():
        print("".join(map(str, path)), probability)
    for b in (0, 1, 2):
        print(f"Score at {b} log(2) = {score(*example, b, law)}")


if __name__ == "__main__":
    main()
