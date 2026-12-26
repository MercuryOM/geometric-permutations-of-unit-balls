# Geometric permutations of non-overlapping unit balls

**MercuryOM · Computer-assisted research manuscript · 27 December 2026**

Can two oriented lines meet the same four congruent balls in the orders **ABCD** and **ACDB**? This manuscript gives a computer-assisted proof that these orders are incompatible. It addresses Conjecture 1 of Ha, Cheong, Goaoc and Yang, [Geometric permutations of non-overlapping unit balls revisited](https://doi.org/10.1016/j.comgeo.2015.12.003) ([author manuscript, §4](https://arxiv.org/pdf/1407.0795#page=8)).

## Statement

Consider a finite family of congruent closed Euclidean balls of positive radius with pairwise disjoint interiors. A transversal meets every ball. Tangencies are allowed, except that a line tangent to two balls at the same contact point is excluded. An order and its reversal count as one geometric permutation.

For every dimension $d\ge 2$ and every $n\ge 4$, the maximum number of geometric permutations is **two**. In dimension one it is one. The new upper-bound cases addressed here are four, five and six balls in dimensions at least three. The two-order lower bound was already known. The result does not concern arbitrary radii or general convex bodies.

## How the proof works

Following the critical-configuration approach of Ha et al., suppose both orders occur and shrink the balls in two stages. The result is one common family for which neither order admits a transversal meeting all four interiors. Normalize the final diameter to one. For the resulting centres define $E_{XY}=\|P_X-P_Y\|^2-1$ and put $a=E_{AB}$, $b=E_{BC}$ and $f=E_{AD}$. Under the joint hypothesis, the two lines force contradictory inequalities on the same three quantities.

| Order | Necessary condition |
| --- | --- |
| ABCD | $f-b-a>\frac54\sqrt a$ |
| ACDB | $f-b-a\le\frac54\sqrt a$ |

The [full proof in Chinese](proof.zh.md) derives the two estimates and explains the passage to arbitrary finite families. The [certificate guide](certificates.zh.md) specifies the interval arithmetic. A closed covering box may touch a point outside the geometric domain. In particular, when the interval lower bound of $p$ is zero, the verifier omits a fractional term and never divides by zero.

## Offline verification

Run in this directory using Python 3.9 or later with assertions enabled. Only the standard library is required.

~~~sh
python -B replay.py
python -B verify.py
~~~

The first command checks [trees.txt](trees.txt) using rational arithmetic and enumerates the four-label orders. The second constructs a covering from scratch using integer bounds. The ABCD and ACDB tests have 6,051 and 375 leaves respectively. Of 66 unordered pairs of orders, 18 survive the two exclusions and no three are pairwise compatible. See [reference output](checks.txt). To regenerate the trees in a working copy, use the --emit option of verify.py.

These computations check the two scalar inequalities and the finite enumeration. The geometric reduction and the argument for arbitrary family sizes require mathematical review. This version does not claim Lean verification or external peer review.

AI tools contributed substantially to the mathematical arguments, code, verification, internal review and writing. All rights reserved for original contributions.
