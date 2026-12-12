/-
Divisor/Defs.lean — Phase 1 base (Mathlib version).

Public interface for the three parallel work packages:
`ReesMatrixZero`, `BrandtSemigroup`, `IsDivisor`, `omegaPow`,
`DGraph`, `SCCDecomposition`, `BipartiteZeroGraph`, `IsSpanningForest`.

No `sorry`, no `axiom`.
-/

import Mathlib

namespace Divisor

/-! ## 1. Powers and the ω-power -/

/-- `powS x n` is the `(n+1)`-st power of `x`. -/
def powS {S : Type*} [Semigroup S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => powS x n * x

@[simp] theorem powS_zero {S : Type*} [Semigroup S] (x : S) : powS x 0 = x := rfl

@[simp] theorem powS_succ {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    powS x (n + 1) = powS x n * x := rfl

theorem powS_mul {S : Type*} [Semigroup S] (x : S) (a b : ℕ) :
    powS x a * powS x b = powS x (a + b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
      have e : a + (b + 1) + 1 = a + b + 2 := by omega
      rw [e, powS_succ, powS_succ, ← mul_assoc, ih]

/-- In a finite semigroup every element has an idempotent power. -/
theorem exists_idempotent_pow {S : Type*} [Semigroup S] [Fintype S]
    (x : S) : ∃ n : ℕ, IsIdempotentElem (powS x n) := by
  classical
  let N := Fintype.card S
  have hcard : Fintype.card S < Fintype.card (Fin (N + 1)) := by simp [N]
  obtain ⟨i, j, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) => powS x k.val) hcard
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have key : ∀ a b : ℕ, a < b → powS x a = powS x b →
      ∃ n : ℕ, IsIdempotentElem (powS x n) := by
    intro a b hab heqab
    set d : ℕ := b - a with hd
    have hdpos : 0 < d := by omega
    have hb : b = a + d := by omega
    have hper : ∀ t : ℕ, powS x (a + t) = powS x (a + t + d) := by
      intro t
      induction t with
      | zero => rw [Nat.add_zero, ← hb]; exact heqab
      | succ t ih =>
          have e1 : a + (t + 1) = a + t + 1 := by omega
          have e2 : a + t + 1 + d = a + t + d + 1 := by omega
          rw [e1, powS_succ, e2, powS_succ, ih]
    set n : ℕ := d * (a + 1) - 1 with hn
    have hpos : 0 < d * (a + 1) := Nat.mul_pos hdpos (Nat.succ_pos a)
    have hn1 : n + 1 = d * (a + 1) := by omega
    have hna : a ≤ n := by
      have h1 : a + 1 ≤ d * (a + 1) := by
        simpa using Nat.mul_le_mul_right (a + 1) hdpos
      omega
    have hsplit : n = a + (n - a) := by omega
    have hiter : ∀ r : ℕ, powS x (a + (n - a) + r * d) = powS x (a + (n - a)) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
          have h1 : (r + 1) * d = r * d + d := by ring
          have h2 : a + (n - a) + (r * d + d) = a + (n - a + r * d) + d := by ring
          have h3 : a + (n - a + r * d) = a + (n - a) + r * d := by ring
          rw [h1, h2, ← hper (n - a + r * d), h3]
          exact ih
    refine ⟨n, ?_⟩
    rw [IsIdempotentElem, powS_mul]
    have hone : n + n + 1 = n + d * (a + 1) := by
      have h : n + n + 1 = n + (n + 1) := by ring
      rw [h, hn1]
    rw [hone]
    have harg : n + d * (a + 1) = a + (n - a) + (a + 1) * d := by
      rw [Nat.mul_comm d (a + 1), ← hsplit]
    rw [harg, hiter (a + 1), ← hsplit]
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact key i.val j.val hlt heq
  · exact key j.val i.val hgt heq.symm

/-- A choice of idempotent power: the ω-power of the paper. -/
noncomputable def omegaPow {S : Type*} [Semigroup S] [Fintype S] (x : S) : S :=
  powS x (Classical.choose (exists_idempotent_pow x))

theorem omegaPow_idem {S : Type*} [Semigroup S] [Fintype S] (x : S) :
    IsIdempotentElem (omegaPow x) :=
  Classical.choose_spec (exists_idempotent_pow x)

/-! ## 2. Bundled finite semigroups and divisors -/

/-- A finite semigroup, bundled. -/
structure FinSemigroup where
  carrier : Type*
  instSemigroup : Semigroup carrier
  instFintype : Fintype carrier
  instDecEq : DecidableEq carrier

attribute [instance] FinSemigroup.instSemigroup FinSemigroup.instFintype FinSemigroup.instDecEq

/-- `Q` is a divisor of the class described by `K` (paper, §1). -/
def IsDivisor (K : FinSemigroup → Prop) (Q : FinSemigroup) : Prop :=
  ∃ S : FinSemigroup, K S ∧ ∃ T : Subsemigroup S.carrier,
    ∃ φ : T →ₙ* Q.carrier, Function.Surjective φ

/-! ## 3. Rees matrix semigroups and Brandt semigroups -/

/-- The carrier of `M⁰(G; I, Λ; P)`: a formal zero adjoined to `I × G × Λ`. -/
abbrev ReesMatrixZero (G : Type*) (I Λ : Type*) (P : Λ → I → Bool) : Type _ :=
  Option (I × G × Λ)

/-- Multiplication in the Rees matrix semigroup. -/
def reesMul (G : Type*) [Group G] (I Λ : Type*) (P : Λ → I → Bool) :
    ReesMatrixZero G I Λ P → ReesMatrixZero G I Λ P → ReesMatrixZero G I Λ P
  | some (i, g, lam), some (j, h, mu) => if P lam j then some (i, g * h, mu) else none
  | _, _ => none

@[simp] theorem reesMul_none_left (G : Type*) [Group G] {I Λ : Type*} (P : Λ → I → Bool)
    (b : ReesMatrixZero G I Λ P) : reesMul G I Λ P none b = none := rfl

@[simp] theorem reesMul_none_right (G : Type*) [Group G] {I Λ : Type*} (P : Λ → I → Bool)
    (a : ReesMatrixZero G I Λ P) : reesMul G I Λ P a none = none := by
  cases a with
  | none => rfl
  | some x => rfl

@[simp] theorem reesMul_some_some (G : Type*) [Group G] {I Λ : Type*} (P : Λ → I → Bool)
    (i : I) (g : G) (lam : Λ) (j : I) (h : G) (mu : Λ) :
    reesMul G I Λ P (some (i, g, lam)) (some (j, h, mu)) =
      (if P lam j then some (i, g * h, mu) else none) := rfl

/-- Associativity of the Rees matrix multiplication. -/
theorem reesMul_assoc (G : Type*) [Group G] {I Λ : Type*}
    (P : Λ → I → Bool) (a b c : ReesMatrixZero G I Λ P) :
    reesMul G I Λ P (reesMul G I Λ P a b) c = reesMul G I Λ P a (reesMul G I Λ P b c) := by
  rcases a with _ | ⟨i, g, lam⟩ <;> rcases b with _ | ⟨j, h, mu⟩ <;>
    rcases c with _ | ⟨k, l, nu⟩ <;>
    simp only [reesMul_none_left, reesMul_none_right, reesMul_some_some]
  by_cases h1 : P lam j = true <;> by_cases h2 : P mu k = true <;>
    simp [h1, h2, mul_assoc]

instance reesSemigroup (G : Type*) [Group G] (I Λ : Type*) [DecidableEq I] [DecidableEq Λ]
    (P : Λ → I → Bool) : Semigroup (ReesMatrixZero G I Λ P) where
  mul := reesMul G I Λ P
  mul_assoc := reesMul_assoc G P

/-- The Brandt semigroup `B_n(G)`: the Rees semigroup with the identity sandwich matrix. -/
def BrandtSemigroup (G : Type*) [Group G] (n : ℕ) : Type _ :=
  ReesMatrixZero G (Fin n) (Fin n) (fun i j => decide (i = j))



/-! ## 4. Graph-theoretic parameter structures (non-vacuity checked below) -/

/-- The directed non-zero product graph of a finite semigroup. -/
structure DGraph (Q : Type*) [Mul Q] [Zero Q] [Fintype Q] [DecidableEq Q] where
  edge : Q → Q → Prop
  decEdge : DecidableRel edge
  edge_mul : ∀ a b, a * b ≠ 0 → edge a b

/-- Strongly connected components with local groups and the condensation DAG. -/
structure SCCDecomposition (Q : Type*) [Mul Q] [Zero Q] [Fintype Q] [DecidableEq Q] where
  comp : Q → ℕ
  topo : ℕ → ℕ
  topo_strict : ∀ a b, comp a ≠ comp b → a * b ≠ 0 → topo (comp a) < topo (comp b)

/-- The bipartite zero-product graph of a finite semigroup. -/
structure BipartiteZeroGraph (Q : Type*) [Mul Q] [Zero Q] [Fintype Q] [DecidableEq Q] where
  labL : Q → Q
  labR : Q → Q
  zero_iff : ∀ a b, a * b ≠ 0 ↔ labL a = labR b

/-- A spanning forest of a `0`-`1` matrix. -/
structure IsSpanningForest {I Λ : Type*} [Fintype I] [Fintype Λ]
    [DecidableEq I] [DecidableEq Λ] (P : Λ → I → Bool) where
  edges : Finset (Λ × I)
  subset : ∀ e ∈ edges, P e.1 e.2 = true
  covers_L : ∀ lam, ∃ i, (lam, i) ∈ edges
  covers_R : ∀ i, ∃ lam, (lam, i) ∈ edges
  forest_count : edges.card ≤ Fintype.card I + Fintype.card Λ - 1

/-- Non-vacuity: the all-ones `2 × 2` matrix has a spanning forest. -/
example : ∃ F : IsSpanningForest (fun (_ : Fin 2) (_ : Fin 2) => true), True :=
  ⟨⟨{(0, 0), (1, 1)}, by decide, by decide, by decide, by decide⟩, trivial⟩


/-! ## 1b. Uniqueness of the idempotent power and functoriality of `omegaPow` -/

/-- Geometric progression of idempotent powers: if `powS x m` is idempotent, then
`powS x (k * (m+1) - 1)` is the same element for every `k ≥ 1`. -/
theorem powS_geom {S : Type*} [Semigroup S] {x : S} {m : ℕ}
    (he : IsIdempotentElem (powS x m)) :
    ∀ k : ℕ, 1 ≤ k → powS x (k * (m + 1) - 1) = powS x m := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        simp
      · have hk1 : 1 ≤ k := hkpos
        have ih' := ih hk1
        have hpos : 0 < k * (m + 1) := Nat.mul_pos hkpos (Nat.succ_pos m)
        have hstep : (k + 1) * (m + 1) - 1 = (k * (m + 1) - 1) + m + 1 := by
          rw [Nat.succ_mul]
          omega
        rw [hstep, ← powS_mul, ih', he]

/-- **Uniqueness of the idempotent power** in a finite cyclic subsemigroup. -/
theorem idem_pow_unique {S : Type*} [Semigroup S] (x : S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (he' : ∃ m : ℕ, e = powS x m) (hf' : ∃ n : ℕ, f = powS x n) : e = f := by
  obtain ⟨m, rfl⟩ := he'
  obtain ⟨n, rfl⟩ := hf'
  -- core: the case `m ≤ n`
  have core : ∀ m n : ℕ, m ≤ n →
      IsIdempotentElem (powS x m) → IsIdempotentElem (powS x n) →
      powS x m = powS x n := by
    intro m n hmn hem hfn
    rcases eq_or_lt_of_le hmn with hEq | hLt
    · rw [hEq]
    · -- `m < n`
      -- (A) `f = e * powS x (n-m-1)`
      have hA : powS x n = powS x m * powS x (n - m - 1) := by
        rw [powS_mul]
        congr 1
        omega
      -- (B) `e = powS x r * f` with `r = (n+2)*(m+1) - n - 2`
      set r : ℕ := (n + 2) * (m + 1) - n - 2 with hr
      have hB : powS x m = powS x r * powS x n := by
        have hge : n + 2 ≤ (n + 2) * (m + 1) := by
          calc n + 2 = (n + 2) * 1 := by ring
            _ ≤ (n + 2) * (m + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le m))
        have hsum : r + n + 1 = (n + 2) * (m + 1) - 1 := by
          rw [hr]
          omega
        have hgeom : powS x ((n + 2) * (m + 1) - 1) = powS x m :=
          powS_geom hem (n + 2) (by omega)
        have hB' : powS x r * powS x n = powS x m := by
          rw [powS_mul, hsum, hgeom]
        exact hB'.symm
      -- `e * f = e`
      have key1 : powS x m * powS x n = powS x m := by
        calc powS x m * powS x n = (powS x r * powS x n) * powS x n := by rw [hB]
          _ = powS x r * (powS x n * powS x n) := by rw [mul_assoc]
          _ = powS x r * powS x n := by rw [hfn]
          _ = powS x m := by rw [← hB]
      -- `e * f = f`
      have key2 : powS x m * powS x n = powS x n := by
        calc powS x m * powS x n = powS x m * (powS x m * powS x (n - m - 1)) := by rw [hA]
          _ = (powS x m * powS x m) * powS x (n - m - 1) := by rw [mul_assoc]
          _ = powS x m * powS x (n - m - 1) := by rw [hem]
          _ = powS x n := by rw [← hA]
      exact key1.symm.trans key2
  rcases le_total m n with hmn | hnm
  · exact core m n hmn he hf
  · exact (core n m hnm hf he).symm

/-- Homomorphisms commute with the power map `powS`. -/
theorem powS_map {S T : Type*} [Semigroup S] [Semigroup T] (φ : S →ₙ* T) (x : S) :
    ∀ n : ℕ, φ (powS x n) = powS (φ x) n
  | 0 => rfl
  | n + 1 => by
      rw [powS_succ, powS_succ, φ.map_mul, powS_map φ x n]

/-- **Functoriality of the ω-power**: every semigroup homomorphism preserves it. -/
theorem map_omegaPow {S T : Type*} [Semigroup S] [Fintype S] [Semigroup T] [Fintype T]
    (φ : S →ₙ* T) (x : S) : φ (omegaPow x) = omegaPow (φ x) := by
  have h1 : powS (φ x) (Classical.choose (exists_idempotent_pow x)) = φ (omegaPow x) := by
    rw [← powS_map φ x]
    rfl
  have hidem : IsIdempotentElem (powS (φ x) (Classical.choose (exists_idempotent_pow x))) := by
    rw [IsIdempotentElem, h1, ← φ.map_mul, omegaPow_idem]
  have huniq := idem_pow_unique (φ x) hidem (omegaPow_idem (φ x))
    ⟨Classical.choose (exists_idempotent_pow x), rfl⟩
    ⟨Classical.choose (exists_idempotent_pow (φ x)), rfl⟩
  rw [omegaPow, powS_map, huniq]

end Divisor
