/-
Divisor/Brandt.lean -- the combinatorial core of Theorem 2.2.

For `B_n(1) = M⁰(1; Fin n, Fin n; I)` we write `bElt i j` for the element
`(i, 1, j)`.  The main result is `prodL_walk`: along a walk
`i = v₀, v₁, …, v_k = j` in the complete bipartite index graph, the product of
the corresponding elements of `B_n(1)` is `(i, 1, j)` — i.e. it depends only on
the two endpoints.  This is exactly the computation underlying the necessity
direction of Theorem 2.2.

No `sorry`, no `axiom`.
-/

import Mathlib.Divisor.Graph

namespace Divisor

open List

/-- The `0`-`1` sandwich matrix of `B_n(1)`. -/
abbrev brandtP (n : ℕ) : Fin n → Fin n → Bool := fun i j => decide (i = j)

/-- The Brandt semigroup `B_n(1)` as a Rees matrix semigroup. -/
abbrev brandtSet (n : ℕ) : Type := ReesMatrixZero PUnit (Fin n) (Fin n) (brandtP n)

/-- The element `(i, 1, j)` of `B_n(1)`. -/
def bElt {n : ℕ} (i j : Fin n) : brandtSet n := some (i, PUnit.unit, j)

instance brandtZero (n : ℕ) : Zero (brandtSet n) := ⟨none⟩

/-- Multiplication of two composable Brandt elements. -/
theorem bElt_mul {n : ℕ} (i j k : Fin n) :
    bElt i j * bElt j k = bElt i k := by
  show reesMul PUnit (Fin n) (Fin n) (brandtP n)
      (some (i, PUnit.unit, j)) (some (j, PUnit.unit, k)) = some (i, PUnit.unit, k)
  rw [reesMul_some_some]
  simp [brandtP]

/-- The Brandt elements attached to the consecutive pairs of a walk. -/
def walkElt {n : ℕ} : List (Fin n) → List (brandtSet n)
  | [] => []
  | [_] => []
  | a :: b :: l => bElt a b :: walkElt (b :: l)

/-- Last vertex of a walk, with a default for the empty list. -/
def lastFin {n : ℕ} (d : Fin n) : List (Fin n) → Fin n
  | [] => d
  | a :: l => l.foldl (fun _ b => b) a

theorem lastFin_cons {n : ℕ} (d a : Fin n) (l : List (Fin n)) :
    lastFin d (a :: l) = lastFin a l := by
  cases l with
  | nil => rfl
  | cons b l => rfl

theorem prodL_cons_cons {S : Type*} [Mul S] [Zero S] (a b : S) (l : List S) :
    prodL (a :: b :: l) = prodL ((a * b) :: l) := by
  simp [prodL, List.foldl_cons]

/-- **Core computation**: the product of the Brandt elements along a walk
`i, j, …` depends only on the first index `i` and the last vertex. -/
theorem prodL_walk {n : ℕ} :
    ∀ (i j : Fin n) (js : List (Fin n)),
      prodL (walkElt (i :: j :: js)) = bElt i (lastFin j js)
  | i, j, [] => rfl
  | i, j, k :: ks => by
      have hstep : walkElt (i :: j :: k :: ks) = bElt i j :: bElt j k :: walkElt (k :: ks) := rfl
      rw [hstep, prodL_cons_cons, bElt_mul]
      have hwalk : (bElt i k :: walkElt (k :: ks)) = walkElt (i :: k :: ks) := rfl
      rw [hwalk, lastFin_cons]
      exact prodL_walk i k ks

end Divisor
