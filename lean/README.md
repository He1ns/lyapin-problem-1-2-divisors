# Lean 4 formalization

The files in `Divisor/` are meant to be copied **inside a Mathlib checkout**, into
`Mathlib/Divisor/`, so that their module names are `Mathlib.Divisor.*`.

The current complete formalization uses namespace `DivisorCore` and consists of
the files listed below. The original `Defs.lean`, `Criteria.lean`, `Graph.lean`,
`Statements.lean`, and `Brandt.lean` are retained as legacy modules (namespace
`Divisor`); they contain earlier auxiliary results, including Lemma 2.1 and
Lemma 4.2, but their theorem statements for the main characterizations are
superseded by the `DivisorCore` modules.

## Building

Tested with Lean `v4.37.0-rc2` and Mathlib commit `9f5e3ee2`.

From the repository root, with `<mathlib>` the path to a Mathlib checkout (after
`lake exe cache get` has been run):

```bash
mkdir -p <mathlib>/Mathlib/Divisor
cp lean/Divisor/*.lean <mathlib>/Mathlib/Divisor/
cd <mathlib>
lake build Mathlib.Divisor.BrandtFull Mathlib.Divisor.ReesFull Mathlib.Divisor.UnboundedVars
```

The build command above covers all six current modules and their dependencies.
To reproduce the axiom audit:

```bash
lake env lean Mathlib/Divisor/AxiomAudit.lean
```

## Current modules (`DivisorCore`)

| File | Lines | Contents |
|---|---:|---|
| `CoreTheorems.lean` | 1075 | ω-powers, zero elements, Rees and Brandt semigroups, `InDRclass` etc., walks `DWalk`/`GWalk`, the criteria, Theorems 2.2 and 3.1, the (C1)/(C2) necessity for Theorem 3.5, and Proposition 1.1. |
| `ExplicitGroups.lean` | 942 | The explicit finite host groups `Unil` and `UAlpha`, `uAlphaEnc`, injectivity results, and the unit-group construction. |
| `BrandtFull.lean` | 1002 | SCC local groups, the explicit Brandt host, and **Theorem 2.3** (full iff). |
| `ReesSCC.lean` | 1390 | SCC decomposition of `D(Q)` (`DReach1`, `DSCC`, `DNontrivSCC`, `DNnil`), Lemma 3.2 (`ReesRep`), Graham–Houghton walks, and Lemma 3.4. |
| `ReesFull.lean` | 1475 | Block chains, the σ-normal form, Lemma 3.3 (`sigmaForm_eq_iff_gdet_eq`), the (C3) necessity and sufficiency, and **Theorem 3.5** (full iff). |
| `UnboundedVars.lean` | 356 | The semigroup `N(k)` and **Theorem 1.2** (`nk_not_in_DRclass`, `nk_subsemigroup_in_DBcomb`). |
| `AxiomAudit.lean` | — | Reproduces the 12-item `#print axioms` audit. |

## Verification status

The current modules contain no `sorry` and no `axiom`. The audit covers

- `proposition_1_1_sl2_prod_not_divisor`,
- `nk_not_in_DRclass`, `nk_subsemigroup_in_DBcomb`,
- `theorem_2_2`, `theorem_2_3`, `theorem_3_1`, `theorem_3_5`,
- `lemma_3_2`, `sigmaForm_eq_iff_gdet_eq`, `lemma_3_4_inactive`,
- `unil_prod_injective`, `uAlphaEnc_injective`.

For all of them, `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]`.

## Legacy modules (`Divisor`)

`Defs.lean`, `Criteria.lean`, `Graph.lean`, `Statements.lean`, and `Brandt.lean`
use the older namespace `Divisor`. They are not required by the build target
above and are kept for historical reference. They can still be built with:

```bash
lake build Mathlib.Divisor.Statements Mathlib.Divisor.Brandt
```

## Not formalized in this release

* the ultraproduct/ω-necessity argument of Theorem 1.3;
* the positive universal (ω)-axiom schema theorem (Theorem 4.2);
* the counting results of Table 1, which are verified by the GAP/Python code in
  `src/` rather than in Lean.
