# Complete Resolution of Distler-Eick Conjecture I

**Author:** Lluis Eriksson  
**License:** MIT (`LICENSE`)

## Overview

This repository accompanies the manuscript *"Finiteness and Field Dependence of Maximal Infinite Paths in Coclass Graphs of Finite Nilpotent Semigroups: Complete Resolution of Distler-Eick Conjecture I"* (`paper/main.tex`).

We unconditionally resolve both clauses of Distler and Eick's Conjecture I (*J. Algebra* 373, 2013, 491-501; arXiv:1208.4383) across all coclasses $r \in \mathbb{N}_0$ and all fields $K$:

1. **Clause (1) (Finiteness) is true for all $r \in \mathbb{N}_0$ and all fields $K$:** every infinite residually nilpotent semigroup $S$ of coclass $r$ yields a canonical split extension $KS = I_K \ltimes J$ ($\dim_K J = r$, $J^{r+1} = 0$, $L_x^r = R_x^r = 0$, structure constants in $\{-2,-1,0,1\}$), giving the field-independent bound $|\mathcal{P}(r,K)| \le (r+1)^{r^2+3r}$.
2. **Clause (2) (Field Independence) holds for $r \in \{0,1,2\}$ and fails for every $r \ge 3$:** we prove $|\mathcal{P}(2,K,2)| = 5$ and $|\mathcal{P}(2,K)| = 6$ for every field $K$ (resolving the Distler-Eick Section 7 conjecture), establish base-change monotonicity $|\mathcal{P}(r,L)| \le |\mathcal{P}(r,K)|$ for every field extension $K \subseteq L$, and prove $|\mathcal{P}(r,K(\sqrt{-1}))| < |\mathcal{P}(r,K)|$ for every $r \ge 3$ whenever $\operatorname{char}(K) \ne 2$ and $-1 \notin (K^\times)^2$, along with unbounded real-vs-complex ($\ge \lfloor (r-1)/2 \rfloor$), rational-vs-real ($\ge \pi(P)$ for $r \ge 2P+3$), and odd-prime finite-field separations.

## Verification Layers

All proofs in `paper/main.tex` are self-contained. Independent finite-range verification and Lean 4.36.0 (`Init`-only) auditing are reproduced via:

```bash
sha256sum --check SHA256SUMS
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
python3 verify/check_tex_parity.py
pytest -W error -v
cd lean && lake build CoclassResolution && lake env lean AuditAxioms.lean && lake env leanchecker --fresh CoclassResolution
```
