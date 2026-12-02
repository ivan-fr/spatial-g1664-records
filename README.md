# Spatial $G_{1664}$: 780 Minimally Rigid Real Embeddings in $\mathbb{R}^3$ and Improved Asymptotic Lower Bound $\Omega(2.70298^{|V|})$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24760365.svg)](https://doi.org/10.5281/zenodo.24760365)
[![CI](https://github.com/ivan-fr/spatial-g1664-records/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/spatial-g1664-records/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean/SpatialG1664.lean)
[![Unified Paper PDF](https://img.shields.io/badge/Unified_Paper-PDF-red)](paper/spatial_3d_lower_bounds.pdf)

> **Unified Paper ([`paper/spatial_3d_lower_bounds.pdf`](paper/spatial_3d_lower_bounds.pdf)):** Consolidates both stages of this work — Stage 1 on $G_{160}$ ([`spatial-g160-records`](https://github.com/ivan-fr/spatial-g160-records), [DOI 10.5281/zenodo.24747112](https://doi.org/10.5281/zenodo.24747112), $144/160 \implies 2.70192^{|V|}$) and Stage 2 on $G_{1664}$ (this repository, $780/1664 \implies 2.70299^{|V|}$) — including the $4\text{D}$ sphere-stabbing coupler move and both unconditional Lean 4.36.0 pure-kernel certification engines. (The standalone $G_{1664}$ note remains archived at [`paper/spatial_g1664_780.pdf`](paper/spatial_g1664_780.pdf).)

An exact small-integer squared edge-length witness (exact integer $K_4$ base tetrahedron, all $24$ squared edge lengths in $[5{,}603,\; 2{,}404{,}740]$) for the $10$-vertex, $24$-edge minimally rigid spatial graph $G_{1664}$ (graph encoding `4894450217603`, $c_3(G_{1664}) = 1664$ from Grasegger–Koutschan–Tsigaridas 2020, `arXiv:1710.08237`, Table `table:enc:fan_3d`; also tabulated in Grasegger 2025, `arXiv:2502.04736`, Table `tab:bounds3d`) achieving **780** pairwise distinct, **Lean-certified minimally infinitesimally rigid** real embeddings in $\mathbb{R}^3$ modulo $SE(3)$ (**390** per $K_4$-base orientation).

Gluing $k$ copies of $G_{1664}$ along their shared rigid $K_4$ tetrahedron yields spatial graphs `FanG1664 k` on $|V| = 6k + 4$ vertices and $|E| = 18k + 6 = 3|V| - 6$ edges with at least **$2 \cdot 390^k$** pairwise distinct real embeddings modulo $SE(3)$ — every single one **formally certified minimally infinitesimally rigid inside the Lean 4.36.0 kernel** — establishing an improved unconditional asymptotic lower bound in $\mathbb{R}^3$:

$$\Omega\!\left(390^{|V|/6}\right) \approx \Omega\!\left(2.7029879^{|V|}\right),$$

strictly surpassing both the published 2018–2022 bound $\Omega(132^{|V|/5}) \approx \Omega(2.65532^{|V|})$ (Bartzos–Emiris–Legerský–Tsigaridas) and our prior Lean-certified $G_{160}$ bound $\Omega(144^{|V|/5}) \approx \Omega(2.70192^{|V|})$ ([DOI 10.5281/zenodo.24747112](https://doi.org/10.5281/zenodo.24747112)).

## Progression & Open Headroom

| Source | Graph | $|V|$ | Base | Real / Complex $SE(3)$ | Reality | Real Growth Rate | Complex Ceiling |
|---|---|---:|---|---|---:|---:|---:|
| Bartzos et al. (2018–2022) | $G_{160}$ | 8 | $K_3$ | $132 / 160$ | 82.5% | $2.65532$ | $2.75946$ |
| Besevic ([`spatial-g160-records`](https://github.com/ivan-fr/spatial-g160-records)) | $G_{160}$ | 8 | $K_3$ | $144 / 160$ | 90.0% | $2.70192$ | $2.75946$ |
| **This repository** | **$G_{1664}$** | **10** | **$K_4$** | **$780 / 1664$** | **46.9%** | **$2.70299$** | **$3.06681$** |
| Open target (Grasegger et al. 2020) | $G_{2560}$ ($J_{17}$) | 10 | $K_3$ | — / $2560$ | — | — | $3.06826$ |
| Open target (Grasegger 2025) | $G_{54272}$ (icosahedron) | 12 | $K_3$ | — / $54272$ | — | — | $3.35787$ |

The numerical step from $G_{160}$ ($2.70192$) to $G_{1664}$ ($2.70299$) is intentionally modest ($+0.04\%$, compared with $+1.75\%$ from $2.65532$ to $2.70192$), and our witness realizes only **46.9%** ($780/1664$) of the complex embeddings of $G_{1664}$ (versus **90.0%** on $G_{160}$). Its primary significance is demonstrating that moving to $10$-vertex graphs already surpasses the $8$-vertex bound even below $50\%$ reality, leaving substantial headroom toward $2.9^n\text{--}3.07^n$ on $G_{1664}$ and $G_{2560}$ (and up to $3.36^n$ on $12$-vertex graphs).

## Exact Integer $K_4$ Witness ($Q = 725$)

Fixed integer $K_4$ base on vertices $\{0, 1, 2, 3\}$ (mapped to canonical code `4894450217603` via $[3,4,5,8,0,1,2,6,7,9]$):
$$p_0 = (0,0,0), \quad p_1 = (180,0,0), \quad p_2 = (108,887,0), \quad p_3 = (62,150,141).$$

| Idx | Edge | $\ell_e^2$ | Idx | Edge | $\ell_e^2$ | Idx | Edge | $\ell_e^2$ |
|---|---|---:|---|---|---:|---|---|---:|
| $e_0$ | `(0,1)` | `32400` | $e_8$ | `(5,1)` | `35871` | $e_{16}$ | `(6,8)` | `135625` |
| $e_1$ | `(0,2)` | `798433` | $e_9$ | `(6,2)` | `786809` | $e_{17}$ | `(0,8)` | `144942` |
| $e_2$ | `(1,2)` | `791953` | $e_{10}$ | `(5,7)` | `1566025` | $e_{18}$ | `(1,8)` | `147191` |
| $e_3$ | `(0,3)` | `46225` | $e_{11}$ | `(6,7)` | `1523445` | $e_{19}$ | `(4,3)` | `68735` |
| $e_4$ | `(1,3)` | `56305` | $e_{12}$ | `(0,7)` | `1559085` | $e_{20}$ | `(4,9)` | `5603` |
| $e_5$ | `(2,3)` | `565166` | $e_{13}$ | `(2,7)` | `2404740` | $e_{21}$ | `(5,9)` | `34990` |
| $e_6$ | `(4,5)` | `41231` | $e_{14}$ | `(4,8)` | `177571` | $e_{22}$ | `(6,9)` | `9846` |
| $e_7$ | `(4,6)` | `14892` | $e_{15}$ | `(5,8)` | `147336` | $e_{23}$ | `(7,9)` | `1521022` |

## Independent Certification Layers

| Layer | Target | Certified Result | Runtime |
|---|---|---|---|
| **Lean 4.36.0** (`lean/`, 16 modules) | `SpatialG1664` | Unconditional pure-kernel proof: **780** minimally infinitesimally rigid $SE(3)$ embeddings of $G_{1664}$ + **$2 \cdot 390^k$** minimally infinitesimally rigid embeddings of `FanG1664 k` + $144^{1/5} < 2.70193 < 2.70298 < 390^{1/6}$ | ~90 s parallel build |
| **310-digit `mpmath`** (`scripts/verify_250digits.py`) | $390 \times 18$ free eqs | Max rel. residual $1.27 \times 10^{-310}$, $\min |\det J| = 6.13 \times 10^{46}$, min $\mathbb{R}^{18}$ sep. $9.9551$ | 16.4 s |
| **Quadratic Banach–Krawczyk** (`Krawczyk.lean`) | All 390 $18 \times 18$ balls | Pure-polynomial zero-calculus contraction: $\max \kappa = 9.03 \times 10^{-4} \le 0.5$ ($> 550\times$ margin), $O(N)$ sorted-coordinate separation ($> 62{,}336\times$ margin) | Pure kernel `decide` |

## Lean 4 Formalization Scope & Axioms

All five exported theorems in [lean/SpatialG1664.lean](lean/SpatialG1664.lean):
- `SpatialG1664.se3_fixing_base_is_id` — triviality of the $SE(3)$-stabilizer of the integer base triangle `(baseP0, baseP1, baseP2)`;
- `SpatialG1664.g1664_has_390_posK4_minimally_rigid_embeddings` — 390 pairwise distinct, minimally infinitesimally rigid positively oriented $K_4$-fixed real embeddings of $G_{1664}$;
- `SpatialG1664.g1664_has_780_minimally_rigid_embeddings` — 780 pairwise distinct, minimally infinitesimally rigid $SE(3)$-normalized real embeddings of $G_{1664}$;
- `SpatialG1664.fan_g1664_asymptotic_lower_bound` — for every $k \in \mathbb{N}$, the $(6k+4)$-vertex, $(18k+6)$-edge $K_4$-fan graph `FanG1664 k` admits $2 \cdot 390^k$ pairwise distinct $SE(3)$-normalized realizations, **every one certified infinitesimally rigid and edge-independent** (removing any single edge yields a strictly non-trivial infinitesimal flex);
- `SpatialG1664.asymptotic_growth_rate_record` — exact separation $132^{1/5} < 2.65533$, $144^{1/5} < 2.70193 < 2.70298 < 390^{1/6}$, and $144^{1/5} < 390^{1/6}$.

All five theorems depend exclusively on the three standard Lean/Mathlib foundations `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms). Generic minimal rigidity of `FanG1664 k` in $\mathbb{R}^3$ follows directly from its Lean-certified minimal infinitesimal rigidity via the Asimow–Roth theorem (1978).

## Reproducing All Checks

```bash
# 1. Lean 4.36.0 unconditional proof (pure kernel, 0 sorry, 0 native_decide)
cd lean && lake build

# 2. Independent 310-digit mpmath verification (isomorphism + all 390 roots + Jacobians)
python3 scripts/verify_250digits.py
```

## Author

Ivan Besevic — ESIEE-IT, Pontoise, France (`ivan.besevic@edu.esiee-it.fr`, ORCID: `0009-0004-4124-1465`).
