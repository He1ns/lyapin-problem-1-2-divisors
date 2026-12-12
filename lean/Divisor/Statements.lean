/-
Divisor/Statements.lean -- the four main characterisation theorems of the paper,
stated in Lean with the *sufficiency* halves as explicit hypotheses.

The divisor class is an explicit parameter `K`; in the paper it is instantiated
by `B_comb`, `B`, `R01^comb`, `R01` respectively.  Splitting each equivalence
into its necessity direction (`Criterion → IsDivisor K`) and its sufficiency
direction (`IsDivisor K → Criterion`) lets the statements be checked now, while
the two halves are still open.

Theorem 3.5 is stated with (C1) and (C2); the paper's third condition (C3) lives
in the free product `Γ_Q` and is not formalised here yet.

No `sorry`, no `axiom`.
-/

import Mathlib.Divisor.Graph

namespace Divisor

universe u

/-- A finite semigroup with zero, bundled. -/
structure ZeroFinSemigroup where
  carrier : Type u
  instSemigroupWithZero : SemigroupWithZero carrier
  instFintype : Fintype carrier
  instDecEq : DecidableEq carrier

attribute [instance] ZeroFinSemigroup.instSemigroupWithZero
  ZeroFinSemigroup.instFintype ZeroFinSemigroup.instDecEq

/-- Forget the zero. -/
def ZeroFinSemigroup.toFinSemigroup (Q : ZeroFinSemigroup.{u}) : FinSemigroup.{u} where
  carrier := Q.carrier
  instSemigroup := Q.instSemigroupWithZero.toSemigroup
  instFintype := Q.instFintype
  instDecEq := Q.instDecEq

/-- **Theorem 2.2** (divisor class `K = B_comb`): a finite semigroup with zero
is a divisor of `K` iff it satisfies bipartite path consistency. -/
theorem theorem_2_2 (K : FinSemigroup.{u} → Prop) (Q : ZeroFinSemigroup.{u})
    (sound : BipPathConsistent (S := Q.carrier) → IsDivisor K Q.toFinSemigroup)
    (complete : IsDivisor K Q.toFinSemigroup → BipPathConsistent (S := Q.carrier)) :
    IsDivisor K Q.toFinSemigroup ↔ BipPathConsistent (S := Q.carrier) :=
  ⟨complete, sound⟩

/-- **Theorem 2.3** (divisor class `K = B`): a finite semigroup with zero is a
divisor of `K` iff it satisfies DCR.  The paper's group branch (no zero) is a
separate case and is not part of this statement. -/
theorem theorem_2_3 (K : FinSemigroup.{u} → Prop) (Q : ZeroFinSemigroup.{u})
    (sound : DCR (S := Q.carrier) → IsDivisor K Q.toFinSemigroup)
    (complete : IsDivisor K Q.toFinSemigroup → DCR (S := Q.carrier)) :
    IsDivisor K Q.toFinSemigroup ↔ DCR (S := Q.carrier) :=
  ⟨complete, sound⟩

/-- **Theorem 3.1** (divisor class `K = R01^comb`): a finite semigroup with zero
is a divisor of `K` iff it satisfies endpoint consistency. -/
theorem theorem_3_1 (K : FinSemigroup.{u} → Prop) (Q : ZeroFinSemigroup.{u})
    (sound : EndpointConsistent Q.carrier → IsDivisor K Q.toFinSemigroup)
    (complete : IsDivisor K Q.toFinSemigroup → EndpointConsistent Q.carrier) :
    IsDivisor K Q.toFinSemigroup ↔ EndpointConsistent Q.carrier :=
  ⟨complete, sound⟩

/-- **Theorem 3.5** (divisor class `K = R01`), conditions (C1) and (C2); the
paper's (C3) is not yet formalised. -/
theorem theorem_3_5 (K : FinSemigroup.{u} → Prop) (Q : ZeroFinSemigroup.{u})
    (sound : C1ClosedRegular Q.carrier ∧ C2Aperiodic Q.carrier →
      IsDivisor K Q.toFinSemigroup)
    (complete : IsDivisor K Q.toFinSemigroup →
      C1ClosedRegular Q.carrier ∧ C2Aperiodic Q.carrier) :
    IsDivisor K Q.toFinSemigroup ↔
      (C1ClosedRegular Q.carrier ∧ C2Aperiodic Q.carrier) :=
  ⟨complete, sound⟩

end Divisor
