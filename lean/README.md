# Lean formalization

`Divisor/Defs.lean` and `Divisor/Criteria.lean` are meant to live **inside a
Mathlib checkout**, in the directory `Mathlib/Divisor/`, so that the module names
are `Mathlib.Divisor.Defs` and `Mathlib.Divisor.Criteria`.

## Building

```bash
# from the root of a Mathlib checkout (with `lake exe cache get` already done)
mkdir -p Mathlib/Divisor
cp lean/Divisor/Defs.lean     Mathlib/Divisor/
cp lean/Divisor/Criteria.lean Mathlib/Divisor/
cp lean/Divisor/Graph.lean    Mathlib/Divisor/
cp lean/Divisor/Statements.lean Mathlib/Divisor/
cp lean/Divisor/Brandt.lean    Mathlib/Divisor/
lake build Mathlib.Divisor.Brandt Mathlib.Divisor.Statements
```

`Defs.lean` has no imports beyond `Mathlib`; `Criteria.lean` imports `Mathlib.Divisor.Defs`; `Graph.lean` imports `Mathlib.Divisor.Criteria`; `Statements.lean` imports `Mathlib.Divisor.Graph`; `Brandt.lean` imports
`Mathlib.Divisor.Graph` as well.

Tested with Lean `v4.37.0-rc2` and Mathlib `9f5e3ee2`.

## Status

`Defs.lean` (286 lines): `powS`, `powS_mul`, `exists_idempotent_pow`,
`omegaPow`, `omegaPow_idem`, `powS_geom`, `idem_pow_unique`, `powS_map`,
`map_omegaPow`, `FinSemigroup`, `IsDivisor`, `ReesMatrixZero`,
`BrandtSemigroup`, `DGraph`, `SCCDecomposition`, `BipartiteZeroGraph`,
`IsSpanningForest`.

`Criteria.lean` (144 lines): zero elements and their uniqueness; the `ω`-power of
an idempotent; **Lemma 2.1** (idempotent lifting, both parts); **Lemma 4.2**
(zero guard, with and without a zero); the walk language (`Walk`, `headD`,
`lastD`, `prodL`, `ClosedWalk`) and the criteria `EndpointConsistent`,
`C1ClosedRegular`, `IdemCore`, `C2Aperiodic`.

`Graph.lean` (85 lines): the class graph `Γ_Q` (`GammaRel`,
`gammaSetoid`, `Gamma`, `ell`, `rr`), the lemma `rr_eq_ell`, legal walks
`WalkG`, and the criteria `BipPathConsistent` (Theorem 2.2) and `DCR`
(Theorem 2.3).

`Statements.lean` (90 lines): `ZeroFinSemigroup`, `toFinSemigroup`, and the
four main characterisations `theorem_2_2`, `theorem_2_3`, `theorem_3_1`,
`theorem_3_5` stated as `IsDivisor K Q ↔ Criterion`, with the sufficiency
direction taken as an explicit hypothesis.

`Brandt.lean` (70 lines): `bElt`, `bElt_mul`, `walkElt`, `lastFin`,
`prodL_walk` -- the computation that a walk in `B_n(1)` multiplies to
`(first, 1, last)`, which is the core of the necessity direction of
Theorem 2.2. `Graph.lean` also contains the concrete graph `D(Q)`
(`dgraphEdge`, `dgraph`) as a `DGraph`.

All theorems are proved: no `sorry`, no `axiom`; `#print axioms` reports only
`propext`, `Classical.choice`, `Quot.sound`.

## Not formalized (see STATUS.md at the repository root)

* sufficiency halves of Theorems 2.2, 2.3, 3.1, 3.5 (explicit host
  constructions, `F₂`-truncated unit groups, `σ`-normal form);
* the ultraproduct argument of Theorem 1.3 and the compactness corollary of
  Theorem 1.2;
* the counting of Table 1 (covered by `src/verify_order6.py` and
  `src/enumerate_1_to_6.g` instead).
