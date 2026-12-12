# lyapin-problem-1-2-divisors

**Algebraic Characterization and Positive Universal (ω)-Axiom Schemas for Divisors of
Finite Brandt Semigroups and 0-1 Rees Matrix Semigroups**

A solution to **Problem 1.2 of the Lyapin Notebook** (arXiv:2604.04763), proposed by
S. Kublanovsky: characterise the divisors of finite Brandt semigroups and of finite
0-1 Rees matrix semigroups, and describe the corresponding positive universal
(ω)-axiom schemas.

---

## 1. The problem

A finite semigroup `Q` is a **divisor** of a class `K` (written `Q ∈ D(K)`) if there
are `S ∈ K`, a subsemigroup `T ≤ S` and a surjective homomorphism `φ : T ↠ Q`.

Problem 1.2 asks, for

* `B_comb`  — finite combinatorial Brandt semigroups `B_n(1)`,
* `B`       — finite Brandt semigroups `B_n(G)`,
* `R01^comb`— finite 0-1 Rees matrix semigroups `M⁰(1; I, Λ; P)`,
* `R01`     — finite 0-1 Rees matrix semigroups `M⁰(G; I, Λ; P)`,

for algebraic characterisations of `D(B_comb)`, `D(B)`, `D(R01^comb)`, `D(R01)`, and
for the corresponding positive universal (ω)-sentences.

## 2. Main results

| # | Statement |
|---|---|
| Thm 2.2 | `Q ∈ D(B_comb)` ⟺ `Q` has a zero and satisfies **bipartite path consistency** in the Graham–Houghton graph `Γ_Q`. |
| Thm 2.3 | `Q ∈ D(B)` ⟺ `Q` is a finite group, or `Q` has a zero and satisfies the **directed-cycle regularity (DCR)**. |
| Thm 3.1 | `Q ∈ D(R01^comb)` ⟺ `Q` is a finite rectangular band, or has a zero and satisfies **endpoint consistency** for walks of `D(Q)`. |
| Thm 3.5 | `Q ∈ D(R01)` ⟺ `Q` is a finite rectangular group, or has a zero and satisfies **(C1)** closed-walk regularity, **(C2)** aperiodicity of the idempotent-generated core, and **(C3)** free-product path consistency. |
| Thm 4.2 | The four recursive families of positive universal (ω)-axiom schemas are sound and complete for the four classes. |

## 3. Counting results (Table 1)

Number of isomorphism classes of semigroups of order `n` satisfying each criterion
(1 ≤ n ≤ 6, all 30767 classes, counted up to isomorphism):

| n | all | D(B_comb) | D(B) | D(R01^comb) | D(R01) |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 5 | 2 | 3 | 4 | 5 |
| 3 | 24 | 5 | 7 | 9 | 11 |
| 4 | 188 | 13 | 20 | 29 | 38 |
| 5 | 1915 | 39 | 64 | 122 | 157 |
| 6 | 28634 | 119 | 220 | 618 | **857** |
| **Σ** | **30767** | **179** | **315** | **783** | **1069** |

The four columns are reproduced exactly by `src/enumerate_1_to_6.g` (GAP +
Smallsemi) and independently by `src/verify_order6.py` (pure Python); see §6 below.
The data are stored in `data/counts_orders_1_to_6.csv`.

## 4. Separating examples

* Order 4, zero-free (2 classes): `SmallSemigroup(4,44) ≅ C₂ × L₂`,
  `SmallSemigroup(4,81) ≅ C₂ × R₂` — in `D(R01) \ (D(B) ∪ D(R01^comb))`.
* Order 5, with zero (10 classes): `SmallSemigroup(5, id)` for
  `id ∈ {332, 468, 631, 830, 832, 930, 942, 944, 1034, 1813}`.
* Order 6: 137 zeros-containing separating classes (e.g. `25105, 29454, 29481`)
  plus the 4 zero-free rectangular groups `C₂×L₃, C₂×R₃, C₃×L₂, C₃×R₂`, i.e. 141 in
  total; and 3 classes in `(D(B) ∩ D(R01^comb)) \ D(B_comb)`, among them
  `M₆ = {0,v,a,c,u,x}` (non-zero products `va = vc = au = cu = x`).
* Order 5 host certificate: `SmallSemigroup(5, 1813)` is a quotient of an 8-element
  subsemigroup `T = {0,2,18,20,21,22,29,30}` of the 33-element host
  `M⁰(C₂; 4, 4; P)` (Appendix A.2).
* Order 6 bridge comparison: `SmallSemigroup(6, 5565)` (idempotent bridge `4² = 4`)
  vs `SmallSemigroup(6, 5566)` (nilpotent bridge `4² = 0_Q`).

## 5. Repository layout

```
lyapin-problem-1-2-divisors/
├── README.md
├── CITATION.cff
├── LICENSE
├── .gitignore
├── .github/workflows/verify.yml    # CI: Python checks + XeLaTeX build
├── paper/
│   ├── main.tex                    # LaTeX source (XeLaTeX)
│   ├── paper.pdf                   # compiled paper (28 pages)
│   └── paper.docx                  # editable Word version
├── data/
│   ├── counts_orders_1_to_6.csv
│   ├── separating_examples.json    # multiplication tables + certificates
│   └── order6_tables.txt           # all 15973 order-6 tables (exported from Smallsemi)
├── src/
│   ├── verify_appendix_examples.py # stdlib only, verifies all appendix data
│   ├── check_criteria.py           # criterion checks on small host semigroups
│   ├── verify_order6.py            # independent Python recomputation, order 6
│   ├── criteria.g                  # GAP implementations of the criteria
│   ├── enumerate_1_to_6.g          # GAP + Smallsemi enumeration (default orders 1-5)
│   ├── run_order5.g, run_order6.g  # order-range entry points
│   ├── export_order6_tables.g      # (re)generates data/order6_tables.txt
│   ├── verify_certificates.g       # GAP certificate checker (quotient tables)
│   └── run_all.py                  # one-command acceptance script
└── lean/Divisor/Defs.lean          # Lean 4 + Mathlib base (no sorry, no axiom)
```

## 6. Verification

Two independent implementations of the four criteria are included.

**(a) GAP + Smallsemi.** `src/enumerate_1_to_6.g` enumerates one representative per
isomorphism-or-anti-isomorphism class (`1, 4, 18, 126, 1160, 15973` classes) and
weights each by 1 if `S ≅ S^op` and by 2 otherwise, which converts the counts to
isomorphism classes (`1, 5, 24, 188, 1915, 28634`). All walk conditions are evaluated
exactly on the finite state space of triples (first element / start class, current
element, current product), so no walk-length bound is involved:

```
order 1..5 : 1/1/1/1, 2/3/4/5, 5/7/9/11, 13/20/29/38, 39/64/122/157
order 6    : 28634, 119, 220, 618, 857
```

**(b) Python.** `src/verify_order6.py` reads `data/order6_tables.txt` and recomputes
the same criteria with independent code; it prints

```
weighted totals: classes=28634 Bcomb=119 B=220 R01comb=618 R01=857
```

The two agree on all four columns for all orders 1–6.

**On condition (C3).** The σ-normal form of Lemma 3.3 records, for every active block,
`(α, κ_r, h_C, κ_c)`; in Rees coordinates the block product is exactly
`(κ_r, h_C, κ_c)`, so σ determines every block product, hence the total product of the
walk. Therefore (C3) is implied by (C1)+(C2) whenever the latter hold, and the D(R01)
column is governed by (C1)+(C2). This is confirmed structurally: for all 857 order-6
classes satisfying (C1)+(C2), every non-trivial SCC of `D(Q)` (joined with `0_Q`) is
completely 0-simple, i.e. the conclusion of Lemma 3.2 holds. The inclusion–exclusion
cross-check is consistent:

```
857 − (220 + 618 − 122) = 141 = 137 + 4,
(122 − 119) = 3  classes in (D(B) ∩ D(R01^comb)) \ D(B_comb).
```

## 7. Requirements

* LaTeX: XeLaTeX with `ctex`, `amsmath`, `amssymb`, `booktabs`, `hyperref`.
* Python 3.10+ (standard library only).
* GAP 4.16.1 with `Semigroups` 5.6.3 and `Smallsemi` 0.7.2 (optional; needed only for
  `enumerate_1_to_6.g`, `verify_certificates.g`, `export_order6_tables.g`).
* Lean 4 with Mathlib (for `lean/Divisor/Defs.lean`; tested with Lean v4.37.0-rc2,
  Mathlib commit 9f5e3ee2).

## 8. Quick start

```bash
python src/verify_appendix_examples.py   # appendix data, no dependencies
python src/check_criteria.py             # criterion checks on small hosts
python src/verify_order6.py              # independent order-6 recomputation
python src/run_all.py                    # full acceptance run (runs GAP if available)

cd paper && xelatex main.tex && xelatex main.tex
cd lean  && lake env lean Divisor/Defs.lean   # requires a Mathlib-enabled project
```

## 9. Lean formalization status

`lean/Divisor/Defs.lean` (286 lines) is the compiled base of the formalization:

* `powS`, `powS_mul`, `exists_idempotent_pow` (pigeonhole via
  `Fintype.exists_ne_map_eq_of_card_lt`);
* `omegaPow`, `omegaPow_idem`, **`idem_pow_unique`**, `powS_map`,
  **`map_omegaPow`** (homomorphisms preserve the ω-power);
* `FinSemigroup`, `IsDivisor`;
* `ReesMatrixZero` and `BrandtSemigroup` with their `Semigroup` instances;
* `DGraph`, `SCCDecomposition`, `BipartiteZeroGraph`, `IsSpanningForest` and a
  `decide`-checked non-vacuity example.

It builds with **zero `sorry` and zero `axiom`** (`#print axioms` lists only
`propext`, `Classical.choice`, `Quot.sound`). The remaining modules
(`NegativeBounds`, `Brandt`, `Rees`, `AxiomSchemas`, `Examples`) are work in progress
and are **not** part of this release.

## 10. Citation and license

**Author:** Gaoli Liu — ORCID <https://orcid.org/0009-0006-0107-736X> — <heins001@qq.com>

```
Liu, Gaoli. lyapin-problem-1-2-divisors: algebraic characterization and positive
universal (omega)-axiom schemas for divisors of finite Brandt and 0-1 Rees matrix
semigroups. Version 1.0.0, 2026. https://github.com/He1ns/lyapin-problem-1-2-divisors
```

See `CITATION.cff`; MIT license (see `LICENSE`). If you use the code or the counting
data, please cite the paper and the Lyapin Notebook (arXiv:2604.04763).

---

## 中文说明（简要）

本仓库给出《Lyapin 笔记本》(arXiv:2604.04763) **Problem 1.2** 的解答：有限 Brandt
半群与 0-1 Rees 矩阵半群四类除子 `D(B_comb)`、`D(B)`、`D(R01^comb)`、`D(R01)` 的
充要代数刻画（定理 2.2、2.3、3.1、3.5），以及与之等价的四族正全称 (ω)-公理模式
（定理 4.2）。

* **计数（表 1）**：1–6 阶全部 30767 个同构类中，四类准则计数为
  **179 / 315 / 783 / 1069**（6 阶分别为 119 / 220 / 618 / 857）。
* **分离反例**：4 阶 2 个无零矩形群；5 阶 10 个含零分离类；6 阶 137 + 4 = 141 个
  分离类，以及 3 个属于 `(D(B) ∩ D(R01^comb)) \ D(B_comb)` 的类（含 `M₆`）；
  5 阶宿主证书 `SmallSemigroup(5,1813)`（33 阶宿主 `M⁰(C₂;4,4;P)` 的 8 元子半群商）。
* **复现**：`python src/run_all.py` 一键验收；Python 与 GAP 两套独立实现给出同样的
  四列计数。
* **形式化**：`lean/Divisor/Defs.lean` 为编译通过、零 `sorry`/零 `axiom` 的 Lean 4
  底座（ω 幂存在性、幂等幂唯一性、同态保持性）。

数据与论文一致；附录 A.3 的 `SmallSemigroup(5,1870)` 表经独立复核无误（零元为 4，
元素 0 是普通元素，`0·2 = 0 ≠ 4` 为合法非零乘积）。
