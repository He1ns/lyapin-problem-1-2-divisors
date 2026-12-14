module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Ring.PUnit
public import Mathlib.Logic.Relation

/-!
# Core Formalization for Lyapin's Notebook Problem 1.2

Self-contained zero-sorry formalization of:
1. Theorem 3.1 (full iff): `InDRcomb Q ↔ EndpointConsistent z`
2. Theorem 2.2 (full iff): `InDBcomb Q ↔ BipPathConsistent z`
3. Theorem 2.3 (necessity): `InDBclass Q → DCR z`
4. Theorem 3.5 (necessity of C1 & C2): `InDRclass Q → C1ClosedRegular z ∧ C2Aperiodic z`
5. Proposition 1.1 (non-pseudovariety): `¬ InDRclass Sl2Prod`
-/

set_option linter.style.numericProjections false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

@[expose] public section

namespace DivisorCore

/-! ## Section 1. Finite Semigroups, ω-Powers, and Zero Elements -/

def powS {S : Type*} [Mul S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => powS x n * x

theorem powS_mul {S : Type*} [Semigroup S] (x : S) (a b : ℕ) :
    powS x a * powS x b = powS x (a + b + 1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    calc
      powS x a * powS x (b + 1) = powS x a * (powS x b * x) := by rw [powS]
      _ = (powS x a * powS x b) * x := by rw [mul_assoc]
      _ = powS x (a + b + 1) * x := by rw [ih]
      _ = powS x (a + b + 1 + 1) := by conv_rhs => rw [powS]
      _ = powS x (a + (b + 1) + 1) := by
        rw [show a + b + 1 + 1 = a + (b + 1) + 1 by omega]

theorem powS_map {S Q : Type*} [Semigroup S] [Semigroup Q]
    (φ : S →ₙ* Q) (x : S) (n : ℕ) :
    φ (powS x n) = powS (φ x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powS, map_mul, ih]

theorem exists_idempotent_pow {S : Type*} [Semigroup S] [Fintype S] (x : S) :
    ∃ n : ℕ, powS x n * powS x n = powS x n := by
  have hlt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card S + 1) => powS x k.1) hlt
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  suffices ∀ a d : ℕ, 0 < d → powS x a = powS x (a + d) →
      ∃ n : ℕ, powS x n * powS x n = powS x n by
    rcases lt_or_gt_of_ne hne with h | h
    · exact this i.1 (j.1 - i.1) (by omega) (by rw [Nat.add_sub_of_le (le_of_lt h)]; exact heq)
    · exact this j.1 (i.1 - j.1) (by omega) (by rw [Nat.add_sub_of_le (le_of_lt h)]; exact heq.symm)
  intro a d hd had
  have hshift : ∀ k : ℕ, powS x (a + k) = powS x (a + d + k) := by
    intro k
    induction k with
    | zero => exact had
    | succ k ih =>
      change powS x (a + k) * x = powS x (a + d + k) * x
      rw [ih]
  have hstep : ∀ r : ℕ, a ≤ r → powS x (r + d) = powS x r := by
    intro r hr
    have h1 : r = a + (r - a) := by omega
    have h2 : r + d = a + d + (r - a) := by omega
    rw [h2, ← hshift (r - a), ← h1]
  have hmult : ∀ m r : ℕ, a ≤ r → powS x (r + m * d) = powS x r := by
    intro m
    induction m with
    | zero => intro r _; simp
    | succ m ih =>
      intro r hr
      have h1 : r + (m + 1) * d = (r + m * d) + d := by
        simp only [Nat.add_mul, one_mul]; omega
      rw [h1, hstep (r + m * d) (by omega), ih r hr]
  let p := (a + 1) * d
  have hp : a + 1 ≤ p := Nat.le_mul_of_pos_right (a + 1) hd
  refine ⟨p - 1, ?_⟩
  rw [powS_mul]
  have hEq : (p - 1) + (p - 1) + 1 = (p - 1) + (a + 1) * d := by omega
  rw [hEq]
  exact hmult (a + 1) (p - 1) (by omega)

theorem powS_idem_mul {S : Type*} [Semigroup S] {x : S} {m : ℕ}
    (hm : powS x m * powS x m = powS x m) (k : ℕ) :
    powS x (k * (m + 1) + m) = powS x m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq : (k + 1) * (m + 1) + m = (k * (m + 1) + m) + m + 1 := by
      simp only [Nat.add_mul, one_mul]; omega
    rw [hEq, ← powS_mul, ih, hm]

theorem idem_pow_unique {S : Type*} [Semigroup S] {x : S} {m n : ℕ}
    (hm : powS x m * powS x m = powS x m)
    (hn : powS x n * powS x n = powS x n) :
    powS x m = powS x n := by
  have hmn : n * (m + 1) + m = m * (n + 1) + n := by
    simp only [Nat.mul_succ]
    rw [Nat.mul_comm n m]
    omega
  rw [← powS_idem_mul hm n, hmn, powS_idem_mul hn m]

noncomputable def omegaPow {S : Type*} [Semigroup S] [Fintype S] (x : S) : S :=
  powS x (Classical.choose (exists_idempotent_pow x))

theorem omegaPow_idem {S : Type*} [Semigroup S] [Fintype S] (x : S) :
    omegaPow x * omegaPow x = omegaPow x :=
  Classical.choose_spec (exists_idempotent_pow x)

theorem omegaPow_of_idem {S : Type*} [Semigroup S] [Fintype S] {e : S} (he : e * e = e) :
    omegaPow e = e :=
  idem_pow_unique (omegaPow_idem e) (show powS e 0 * powS e 0 = powS e 0 from he)

theorem map_omegaPow {S Q : Type*} [Semigroup S] [Fintype S] [Semigroup Q] [Fintype Q]
    (φ : S →ₙ* Q) (x : S) :
    φ (omegaPow x) = omegaPow (φ x) := by
  unfold omegaPow
  rw [powS_map]
  have hid : powS (φ x) (Classical.choose (exists_idempotent_pow x)) *
      powS (φ x) (Classical.choose (exists_idempotent_pow x)) =
      powS (φ x) (Classical.choose (exists_idempotent_pow x)) := by
    rw [← powS_map, ← map_mul, Classical.choose_spec (exists_idempotent_pow x)]
  exact idem_pow_unique hid (Classical.choose_spec (exists_idempotent_pow (φ x)))

def IsZero {Q : Type*} [Mul Q] (z : Q) : Prop :=
  ∀ t : Q, z * t = z ∧ t * z = z

theorem zero_unique {Q : Type*} [Mul Q] {z₁ z₂ : Q} (h₁ : IsZero z₁) (h₂ : IsZero z₂) :
    z₁ = z₂ := by
  have a := (h₁ z₂).1
  have b := (h₂ z₁).2
  exact a.symm.trans b

theorem group_idem_eq_one {G : Type*} [Group G] {g : G} (h : g * g = g) : g = 1 := by
  have h1 := congrArg (g⁻¹ * ·) h
  simpa [mul_assoc] using h1

/-! ## Section 2. 0-1 Rees Matrix Semigroups and Divisor Classes -/

@[ext]
structure Rees0 (I G Λ : Type) (P : Λ → I → Bool) where
  val : Option (I × G × Λ)

def reesMul {I G Λ : Type} [Mul G] {P : Λ → I → Bool}
    (a b : Rees0 I G Λ P) : Rees0 I G Λ P :=
  ⟨match a.val, b.val with
   | some (i, g, l), some (j, h, m) => if P l j then some (i, g * h, m) else none
   | _, _ => none⟩

theorem reesMul_assoc {I G Λ : Type} [Semigroup G] {P : Λ → I → Bool}
    (a b c : Rees0 I G Λ P) :
    reesMul (reesMul a b) c = reesMul a (reesMul b c) := by
  obtain ⟨av⟩ := a
  obtain ⟨bv⟩ := b
  obtain ⟨cv⟩ := c
  cases av with
  | none => simp [reesMul]
  | some p =>
    obtain ⟨i, g, l⟩ := p
    cases bv with
    | none => simp [reesMul]
    | some q =>
      obtain ⟨j, h, m⟩ := q
      cases cv with
      | none => simp [reesMul]
      | some r =>
        obtain ⟨k, r, n⟩ := r
        by_cases h1 : P l j <;> by_cases h2 : P m k <;>
        simp [reesMul, h1, h2, mul_assoc]

instance {I G Λ : Type} [Semigroup G] {P : Λ → I → Bool} : Semigroup (Rees0 I G Λ P) where
  mul := reesMul
  mul_assoc := reesMul_assoc

instance {I G Λ : Type} [Fintype I] [Fintype G] [Fintype Λ] {P : Λ → I → Bool} :
    Fintype (Rees0 I G Λ P) :=
  Fintype.ofEquiv (Option (I × G × Λ))
    { toFun := Rees0.mk
      invFun := Rees0.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def IsRegularMatrix {I Λ : Type} (P : Λ → I → Bool) : Prop :=
  (∀ l : Λ, ∃ i : I, P l i = true) ∧ (∀ i : I, ∃ l : Λ, P l i = true)

def brandtP (I : Type) [DecidableEq I] : I → I → Bool :=
  fun i j => decide (i = j)

theorem brandtP_regular (I : Type) [DecidableEq I] : IsRegularMatrix (brandtP I) :=
  ⟨fun i => ⟨i, by simp [brandtP]⟩, fun i => ⟨i, by simp [brandtP]⟩⟩

def InDBcomb (Q : Type) [Semigroup Q] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : DecidableEq I)
    (T : Subsemigroup (Rees0 I Unit I (brandtP I))) (φ : T →ₙ* Q),
    Function.Surjective φ

def InDBclass (Q : Type) [Semigroup Q] : Prop :=
  ∃ (I G : Type) (_ : Fintype I) (_ : Fintype G) (_ : Nonempty I)
    (_ : DecidableEq I) (_ : Group G)
    (T : Subsemigroup (Rees0 I G I (brandtP I))) (φ : T →ₙ* Q),
    Function.Surjective φ

def InDRcomb (Q : Type) [Semigroup Q] : Prop :=
  ∃ (I Λ : Type) (_ : Fintype I) (_ : Fintype Λ) (_ : Nonempty I) (_ : Nonempty Λ)
    (P : Λ → I → Bool), IsRegularMatrix P ∧
    ∃ (T : Subsemigroup (Rees0 I Unit Λ P)) (φ : T →ₙ* Q),
      Function.Surjective φ

def InDRclass (Q : Type) [Semigroup Q] : Prop :=
  ∃ (I Λ G : Type) (_ : Fintype I) (_ : Fintype Λ) (_ : Fintype G)
    (_ : Nonempty I) (_ : Nonempty Λ) (_ : Group G)
    (P : Λ → I → Bool), IsRegularMatrix P ∧
    ∃ (T : Subsemigroup (Rees0 I G Λ P)) (φ : T →ₙ* Q),
      Function.Surjective φ

theorem rees_none_maps_to_zero {I G Λ Q : Type} [Semigroup G] [Semigroup Q]
    {P : Λ → I → Bool} {T : Subsemigroup (Rees0 I G Λ P)}
    {φ : T →ₙ* Q} (hsurj : Function.Surjective φ)
    {z : Q} (hz : IsZero z) {t : T} (ht : t.1.val = none) :
    φ t = z := by
  have hzero : IsZero (φ t) := by
    intro q
    obtain ⟨u, rfl⟩ := hsurj q
    constructor
    · rw [← map_mul]; congr 1; apply Subtype.ext; apply Rees0.ext
      change (reesMul t.1 u.1).val = t.1.val; simp [reesMul, ht]
    · rw [← map_mul]; congr 1; apply Subtype.ext; apply Rees0.ext
      change (reesMul u.1 t.1).val = t.1.val; simp [reesMul, ht]
  exact zero_unique hzero hz

theorem rees_powS_diag {I G Λ : Type} [Group G] {P : Λ → I → Bool}
    {T : Subsemigroup (Rees0 I G Λ P)} {t : T} {i : I} {g : G} {l : Λ}
    (ht : t.1.val = some (i, g, l)) (hP : P l i = true) (n : ℕ) :
    (powS t n).1.val = some (i, powS g n, l) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    change (reesMul (powS t n).1 t.1).val = some (i, powS g n * g, l)
    rw [reesMul, ih, ht]
    simp [hP]

theorem rees_omegaPow_diag {I G Λ : Type} [Fintype I] [Fintype G] [Fintype Λ] [Group G]
    {P : Λ → I → Bool} {T : Subsemigroup (Rees0 I G Λ P)} [Fintype T]
    {t : T} {i : I} {g : G} {l : Λ}
    (ht : t.1.val = some (i, g, l)) (hP : P l i = true) :
    (omegaPow t).1.val = some (i, 1, l) := by
  have hm : (omegaPow t).1.val = some (i, powS g (Classical.choose (exists_idempotent_pow t)), l) :=
    rees_powS_diag ht hP _
  have hid := congrArg (fun x : T => x.1.val) (omegaPow_idem t)
  change (reesMul (omegaPow t).1 (omegaPow t).1).val = (omegaPow t).1.val at hid
  rw [reesMul, hm] at hid
  simp only [hP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hid
  have h1 : powS g (Classical.choose (exists_idempotent_pow t)) = 1 :=
    group_idem_eq_one hid.2.1
  rw [hm, h1]

/-! ## Section 3. Theorem 3.1: Combinatorial 0-1 Rees Divisors (Full Iff) -/

abbrev Qnz {Q : Type} (z : Q) := { x : Q // x ≠ z }

inductive DWalk {Q : Type} [Mul Q] (z : Q) : Q → Q → Type
  | single (x : Q) (hx : x ≠ z) : DWalk z x x
  | cons {x y w : Q} (hx : x ≠ z) (hxy : x * y ≠ z) (rest : DWalk z y w) : DWalk z x w

def DWalk.prod {Q : Type} [Mul Q] {z a b : Q} : DWalk z a b → Q
  | .single x _ => x
  | .cons (x := x) _ _ rest => x * rest.prod

def DWalk.append {Q : Type} [Mul Q] {z a b c d : Q}
    (w1 : DWalk z a b) (hbc : b * c ≠ z) (w2 : DWalk z c d) : DWalk z a d :=
  match w1 with
  | .single x hx => .cons hx hbc w2
  | .cons hx hxy rest => .cons hx hxy (rest.append hbc w2)

theorem DWalk.prod_append {Q : Type} [Semigroup Q] {z a b c d : Q}
    (w1 : DWalk z a b) (hbc : b * c ≠ z) (w2 : DWalk z c d) :
    (w1.append hbc w2).prod = w1.prod * w2.prod := by
  induction w1 with
  | single _ _ => rfl
  | cons _ _ rest ih => simp only [DWalk.append, DWalk.prod, ih, mul_assoc]

theorem DWalk.fst_ne {Q : Type} [Mul Q] {z a b : Q} (w : DWalk z a b) : a ≠ z := by
  cases w with
  | single _ hx => exact hx
  | cons hx _ _ => exact hx

theorem DWalk.snd_ne {Q : Type} [Mul Q] {z a b : Q} (w : DWalk z a b) : b ≠ z := by
  induction w with
  | single _ hx => exact hx
  | cons _ _ rest ih => exact ih

theorem DWalk.prod_ends_right {Q : Type} [Semigroup Q] {z a b : Q} (w : DWalk z a b) :
    w.prod = b ∨ ∃ u : Q, w.prod = u * b := by
  induction w with
  | single _ _ => exact Or.inl rfl
  | cons hx hxy rest ih =>
    rename_i x y w
    rcases ih with h | ⟨u, h⟩
    · exact Or.inr ⟨x, by simp [DWalk.prod, h]⟩
    · exact Or.inr ⟨x * u, by simp [DWalk.prod, h, mul_assoc]⟩

theorem DWalk.prod_starts_left {Q : Type} [Semigroup Q] {z a b : Q} (w : DWalk z a b) :
    w.prod = a ∨ ∃ v : Q, w.prod = a * v := by
  cases w with
  | single _ _ => exact Or.inl rfl
  | cons _ _ rest => exact Or.inr ⟨rest.prod, rfl⟩

theorem DWalk.prod_mul_eq_zero {Q : Type} [Semigroup Q] {z a b c d : Q}
    (hz : IsZero z) (w1 : DWalk z a b) (w2 : DWalk z c d) (hbc : b * c = z) :
    w1.prod * w2.prod = z := by
  rcases w1.prod_ends_right with h1 | ⟨u, h1⟩ <;>
  rcases w2.prod_starts_left with h2 | ⟨v, h2⟩ <;>
  rw [h1, h2]
  · exact hbc
  · rw [← mul_assoc, hbc, (hz v).1]
  · rw [mul_assoc, hbc, (hz u).2]
  · rw [mul_assoc, ← mul_assoc b c v, hbc, (hz v).1, (hz u).2]

def EndpointConsistent {Q : Type} [Mul Q] (z : Q) : Prop :=
  ∀ {a b : Q} (w1 w2 : DWalk z a b), w1.prod = w2.prod

theorem DWalk.prod_eq_of_eq {Q : Type} [Mul Q] {z a b a' b' : Q}
    (hec : EndpointConsistent z) (ha : a' = a) (hb : b' = b)
    (w' : DWalk z a' b') (w : DWalk z a b) : w'.prod = w.prod := by
  subst ha; subst hb; exact hec w' w

/-- Lifting a `DWalk` into any subsemigroup `T ≤ Rees0 I G Λ P`. -/
theorem dwalk_lift {I G Λ Q : Type} [Semigroup G] [Semigroup Q]
    {P : Λ → I → Bool} {T : Subsemigroup (Rees0 I G Λ P)}
    {φ : T →ₙ* Q} (hsurj : Function.Surjective φ)
    {z : Q} (hz : IsZero z)
    (lift : Q → T) (hlift : ∀ q, φ (lift q) = q)
    {a b : Q} (w : DWalk z a b) :
    ∃ (t : T) (i : I) (g : G) (l : Λ) (g₁ g₂ : G) (l₁ : Λ) (i₂ : I),
      (lift a).1.val = some (i, g₁, l₁) ∧
      (lift b).1.val = some (i₂, g₂, l) ∧
      t.1.val = some (i, g, l) ∧
      φ t = w.prod := by
  induction w with
  | single x hx =>
    have hne : (lift x).1.val ≠ none := by
      intro hnone
      exact hx (by rw [← hlift x]; exact rees_none_maps_to_zero hsurj hz hnone)
    obtain ⟨p, hval⟩ : ∃ p : I × G × Λ, (lift x).1.val = some p := by
      cases h : (lift x).1.val with
      | none => exact absurd h hne
      | some p => exact ⟨p, rfl⟩
    obtain ⟨i, g, l⟩ := p
    exact ⟨lift x, i, g, l, g, g, l, i, hval, hval, hval, hlift x⟩
  | cons hx hxy rest ih =>
    rename_i x y d
    obtain ⟨t_r, iy, gr, ld, gy, gd, ly, id_, hy_val, hd_val, tr_val, hphi_r⟩ := ih
    have hx_ne : (lift x).1.val ≠ none := by
      intro hnone
      exact hx (by rw [← hlift x]; exact rees_none_maps_to_zero hsurj hz hnone)
    obtain ⟨px, hx_val⟩ : ∃ px : I × G × Λ, (lift x).1.val = some px := by
      cases h : (lift x).1.val with
      | none => exact absurd h hx_ne
      | some p => exact ⟨p, rfl⟩
    obtain ⟨ix, gx, lx⟩ := px
    have hmul_ne : (lift x * lift y).1.val ≠ none := by
      intro hnone
      have := rees_none_maps_to_zero hsurj hz hnone
      rw [map_mul, hlift x, hlift y] at this
      exact hxy this
    have hP : P lx iy = true := by
      change (reesMul (lift x).1 (lift y).1).val ≠ none at hmul_ne
      rw [reesMul, hx_val, hy_val] at hmul_ne
      cases h : P lx iy
      · simp [h] at hmul_ne
      · rfl
    refine ⟨lift x * t_r, ix, gx * gr, ld, gx, gd, lx, id_, hx_val, hd_val, ?_, ?_⟩
    · change (reesMul (lift x).1 t_r.1).val = some (ix, gx * gr, ld)
      rw [reesMul, hx_val, tr_val]
      simp [hP]
    · rw [map_mul, hlift x, hphi_r]; rfl

theorem theorem_3_1_necessity {Q : Type} [Semigroup Q] {z : Q} (hz : IsZero z)
    (hdiv : InDRcomb Q) : EndpointConsistent z := by
  rcases hdiv with ⟨I, Λ, _, _, _, _, P, _, T, φ, hsurj⟩
  let lift : Q → T := fun q => Classical.choose (hsurj q)
  have hlift : ∀ q, φ (lift q) = q := fun q => Classical.choose_spec (hsurj q)
  intro a b w1 w2
  obtain ⟨t1, i1, ⟨⟩, l1, _, _, _, _, ha1, hb1, ht1, hphi1⟩ :=
    dwalk_lift hsurj hz lift hlift w1
  obtain ⟨t2, i2, ⟨⟩, l2, _, _, _, _, ha2, hb2, ht2, hphi2⟩ :=
    dwalk_lift hsurj hz lift hlift w2
  have hi : i1 = i2 := by
    have h := ha1.symm.trans ha2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1
  have hl : l1 = l2 := by
    have h := hb1.symm.trans hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2
  have ht : t1 = t2 := by
    apply Subtype.ext; apply Rees0.ext
    rw [ht1, ht2, hi, hl]
  rw [← hphi1, ← hphi2, ht]

def reesHostP {Q : Type} [Mul Q] [DecidableEq Q] (z : Q) :
    Option (Qnz z) → Option (Qnz z) → Bool
  | some a, some b => decide (a.1 * b.1 ≠ z)
  | _, _ => true

theorem reesHostP_regular {Q : Type} [Mul Q] [DecidableEq Q] (z : Q) :
    IsRegularMatrix (reesHostP z) :=
  ⟨fun l => ⟨none, by cases l <;> rfl⟩, fun i => ⟨none, by cases i <;> rfl⟩⟩

def reesSub {Q : Type} [Semigroup Q] [DecidableEq Q] (z : Q) :
    Subsemigroup (Rees0 (Option (Qnz z)) Unit (Option (Qnz z)) (reesHostP z)) where
  carrier := { s | s.val = none ∨
    ∃ (a b : Qnz z), s.val = some (some a, (), some b) ∧ Nonempty (DWalk z a.1 b.1) }
  mul_mem' := by
    rintro s1 s2 (h1 | ⟨a, b, h1, ⟨w1⟩⟩) (h2 | ⟨c, d, h2, ⟨w2⟩⟩)
    · left; change (reesMul s1 s2).val = none; rw [reesMul, h1]
    · left; change (reesMul s1 s2).val = none; rw [reesMul, h1]
    · left; change (reesMul s1 s2).val = none; rw [reesMul, h1, h2]
    · by_cases hbc : b.1 * c.1 ≠ z
      · right
        refine ⟨a, d, ?_, ⟨w1.append hbc w2⟩⟩
        change (reesMul s1 s2).val = some (some a, (), some d)
        rw [reesMul, h1, h2]
        simp [reesHostP, hbc]
      · left
        change (reesMul s1 s2).val = none
        rw [reesMul, h1, h2]
        simp [reesHostP, hbc]

noncomputable def reesPhi {Q : Type} [Semigroup Q] [DecidableEq Q] (z : Q)
    (t : reesSub z) : Q :=
  open Classical in
  if h : ∃ (a b : Qnz z), t.1.val = some (some a, (), some b) ∧ Nonempty (DWalk z a.1 b.1)
  then (Classical.choice (Classical.choose_spec (Classical.choose_spec h)).2).prod
  else z

theorem reesPhi_eq_walk_prod {Q : Type} [Semigroup Q] [DecidableEq Q] {z : Q}
    (hec : EndpointConsistent z) {t : reesSub z} {a b : Qnz z}
    (ht : t.1.val = some (some a, (), some b)) (w : DWalk z a.1 b.1) :
    reesPhi z t = w.prod := by
  classical
  have hex : ∃ (a' b' : Qnz z), t.1.val = some (some a', (), some b') ∧
      Nonempty (DWalk z a'.1 b'.1) := ⟨a, b, ht, ⟨w⟩⟩
  unfold reesPhi
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hEq := hspec.1.symm.trans ht
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  exact DWalk.prod_eq_of_eq hec (congrArg Subtype.val hEq.1) (congrArg Subtype.val hEq.2.2) _ w

theorem reesPhi_none {Q : Type} [Semigroup Q] [DecidableEq Q] {z : Q}
    {t : reesSub z} (ht : t.1.val = none) :
    reesPhi z t = z := by
  classical
  unfold reesPhi
  rw [dite_eq_right]
  rintro ⟨a, b, h, _⟩
  rw [ht] at h
  simp at h

theorem theorem_3_1_sufficiency {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q]
    {z : Q} (hz : IsZero z) (hec : EndpointConsistent z) : InDRcomb Q := by
  refine ⟨Option (Qnz z), Option (Qnz z), inferInstance, inferInstance, ⟨none⟩, ⟨none⟩,
    reesHostP z, reesHostP_regular z, reesSub z, ?_, ?_⟩
  · refine ⟨reesPhi z, ?_⟩
    intro t1 t2
    rcases t1.2 with h1 | ⟨a, b, h1, ⟨w1⟩⟩
    · have h12 : (t1 * t2).1.val = none := by
        change (reesMul t1.1 t2.1).val = none; rw [reesMul, h1]
      rw [reesPhi_none h12, reesPhi_none h1, (hz _).1]
    · rcases t2.2 with h2 | ⟨c, d, h2, ⟨w2⟩⟩
      · have h12 : (t1 * t2).1.val = none := by
          change (reesMul t1.1 t2.1).val = none; rw [reesMul, h1, h2]
        rw [reesPhi_none h12, reesPhi_none h2, (hz _).2]
      · rw [reesPhi_eq_walk_prod hec h1 w1, reesPhi_eq_walk_prod hec h2 w2]
        by_cases hbc : b.1 * c.1 ≠ z
        · have h12 : (t1 * t2).1.val = some (some a, (), some d) := by
            change (reesMul t1.1 t2.1).val = some (some a, (), some d)
            rw [reesMul, h1, h2]; simp [reesHostP, hbc]
          rw [reesPhi_eq_walk_prod hec h12 (w1.append hbc w2), DWalk.prod_append]
        · push Not at hbc
          have h12 : (t1 * t2).1.val = none := by
            change (reesMul t1.1 t2.1).val = none
            rw [reesMul, h1, h2]; simp [reesHostP, hbc]
          rw [reesPhi_none h12, DWalk.prod_mul_eq_zero hz w1 w2 hbc]
  · intro q
    by_cases hq : q = z
    · refine ⟨⟨⟨none⟩, Or.inl rfl⟩, ?_⟩
      rw [hq]; exact reesPhi_none rfl
    · let x : Qnz z := ⟨q, hq⟩
      let t : reesSub z := ⟨⟨some (some x, (), some x)⟩, Or.inr ⟨x, x, rfl, ⟨.single q hq⟩⟩⟩
      refine ⟨t, ?_⟩
      change reesPhi z t = q
      exact reesPhi_eq_walk_prod hec rfl (.single x.1 x.2)

theorem theorem_3_1 {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q]
    {z : Q} (hz : IsZero z) :
    InDRcomb Q ↔ EndpointConsistent z :=
  ⟨theorem_3_1_necessity hz, theorem_3_1_sufficiency hz⟩

/-! ## Section 4. Theorem 2.2: Combinatorial Brandt Divisors (Full Iff) -/

def GammaGen {Q : Type} [Mul Q] (z : Q) : (Qnz z ⊕ Qnz z) → (Qnz z ⊕ Qnz z) → Prop
  | Sum.inr x, Sum.inl y => x.1 * y.1 ≠ z
  | _, _ => False

def gammaSetoid {Q : Type} [Mul Q] (z : Q) : Setoid (Qnz z ⊕ Qnz z) where
  r := Relation.EqvGen (GammaGen z)
  iseqv :=
    ⟨fun _ => Relation.EqvGen.refl _,
     fun h => Relation.EqvGen.symm _ _ h,
     fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩

def GammaVertex {Q : Type} [Mul Q] (z : Q) : Type :=
  Quotient (gammaSetoid z)

def ell {Q : Type} [Mul Q] (z : Q) (x : Qnz z) : GammaVertex z :=
  Quotient.mk (gammaSetoid z) (Sum.inl x)

def rr {Q : Type} [Mul Q] (z : Q) (x : Qnz z) : GammaVertex z :=
  Quotient.mk (gammaSetoid z) (Sum.inr x)

theorem rr_eq_ell {Q : Type} [Mul Q] {z : Q} {x y : Qnz z} (h : x.1 * y.1 ≠ z) :
    rr z x = ell z y :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

inductive GWalk {Q : Type} [Mul Q] (z : Q) : GammaVertex z → GammaVertex z → Type
  | single (x : Qnz z) : GWalk z (ell z x) (rr z x)
  | cons {u v : GammaVertex z} (x : Qnz z) (h : rr z x = u) (rest : GWalk z u v) :
      GWalk z (ell z x) v

def GWalk.prod {Q : Type} [Mul Q] {z : Q} {u v : GammaVertex z} : GWalk z u v → Q
  | .single x => x.1
  | .cons x _ rest => x.1 * rest.prod

def GWalk.append {Q : Type} [Mul Q] {z : Q} {u v v' w : GammaVertex z}
    (w1 : GWalk z u v) (h : v = v') (w2 : GWalk z v' w) : GWalk z u w :=
  match w1 with
  | .single x => .cons x h w2
  | .cons x h' rest => .cons x h' (rest.append h w2)

theorem GWalk.prod_append {Q : Type} [Semigroup Q] {z : Q} {u v v' w : GammaVertex z}
    (w1 : GWalk z u v) (h : v = v') (w2 : GWalk z v' w) :
    (w1.append h w2).prod = w1.prod * w2.prod := by
  induction w1 with
  | single _ => rfl
  | cons _ _ rest ih => simp only [GWalk.append, GWalk.prod, ih, mul_assoc]

theorem GWalk.prod_ends_right {Q : Type} [Semigroup Q] {z : Q} {u v : GammaVertex z}
    (w : GWalk z u v) :
    ∃ x : Qnz z, rr z x = v ∧ (w.prod = x.1 ∨ ∃ p : Q, w.prod = p * x.1) := by
  induction w with
  | single x => exact ⟨x, rfl, Or.inl rfl⟩
  | cons x _ rest ih =>
    rcases ih with ⟨y, hy, h | ⟨p, h⟩⟩
    · exact ⟨y, hy, Or.inr ⟨x.1, by simp [GWalk.prod, h]⟩⟩
    · exact ⟨y, hy, Or.inr ⟨x.1 * p, by simp [GWalk.prod, h, mul_assoc]⟩⟩

theorem GWalk.prod_starts_left {Q : Type} [Semigroup Q] {z : Q} {u v : GammaVertex z}
    (w : GWalk z u v) :
    ∃ y : Qnz z, ell z y = u ∧ (w.prod = y.1 ∨ ∃ q : Q, w.prod = y.1 * q) := by
  cases w with
  | single y => exact ⟨y, rfl, Or.inl rfl⟩
  | cons y _ rest => exact ⟨y, rfl, Or.inr ⟨rest.prod, rfl⟩⟩

theorem GWalk.prod_mul_eq_zero {Q : Type} [Semigroup Q] {z : Q} {u v v' w : GammaVertex z}
    (hz : IsZero z) (w1 : GWalk z u v) (w2 : GWalk z v' w) (hne : v ≠ v') :
    w1.prod * w2.prod = z := by
  obtain ⟨x, hx, h1⟩ := w1.prod_ends_right
  obtain ⟨y, hy, h2⟩ := w2.prod_starts_left
  have hxy : x.1 * y.1 = z := by
    by_contra hne'
    exact hne (hx.symm.trans ((rr_eq_ell hne').trans hy))
  rcases h1 with h1 | ⟨p, h1⟩ <;>
  rcases h2 with h2 | ⟨q, h2⟩ <;>
  rw [h1, h2]
  · exact hxy
  · rw [← mul_assoc, hxy, (hz q).1]
  · rw [mul_assoc, hxy, (hz p).2]
  · rw [mul_assoc, ← mul_assoc x.1 y.1 q, hxy, (hz q).1, (hz p).2]

def BipPathConsistent {Q : Type} [Mul Q] (z : Q) : Prop :=
  ∀ {u v : GammaVertex z} (w1 w2 : GWalk z u v), w1.prod = w2.prod

theorem GWalk.prod_eq_of_eq {Q : Type} [Mul Q] {z : Q} {u v u' v' : GammaVertex z}
    (hbip : BipPathConsistent z) (hu : u' = u) (hv : v' = v)
    (w' : GWalk z u' v') (w : GWalk z u v) : w'.prod = w.prod := by
  subst hu; subst hv; exact hbip w' w

/-- Induced vertex map `ψ : GammaVertex z → I` for any Brandt divisor `T ≤ B_I(G)`. -/
theorem brandt_vertex_map {I G Q : Type} [DecidableEq I] [Semigroup G] [Semigroup Q]
    {T : Subsemigroup (Rees0 I G I (brandtP I))}
    {φ : T →ₙ* Q} (hsurj : Function.Surjective φ)
    {z : Q} (hz : IsZero z)
    (lift : Q → T) (hlift : ∀ q, φ (lift q) = q) :
    ∃ ψ : GammaVertex z → I,
      ∀ x : Qnz z, ∃ g : G, (lift x.1).1.val = some (ψ (ell z x), g, ψ (rr z x)) := by
  have hsome : ∀ x : Qnz z, ∃ p : I × G × I, (lift x.1).1.val = some p := by
    intro x
    cases h : (lift x.1).1.val with
    | none =>
      exact absurd (by rw [← hlift x.1]; exact rees_none_maps_to_zero hsurj hz h) x.2
    | some p => exact ⟨p, rfl⟩
  let f : Qnz z ⊕ Qnz z → I
    | Sum.inl x => (Classical.choose (hsome x)).1
    | Sum.inr x => (Classical.choose (hsome x)).2.2
  have hwd : ∀ a b, (gammaSetoid z).r a b → f a = f b := by
    intro a b hab
    induction hab with
    | rel p q hpq =>
      cases p with
      | inl _ => exact False.elim hpq
      | inr x =>
        cases q with
        | inr _ => exact False.elim hpq
        | inl y =>
          have hxy : x.1 * y.1 ≠ z := hpq
          have hmul_ne : (lift x.1 * lift y.1).1.val ≠ none := by
            intro hnone
            have := rees_none_maps_to_zero hsurj hz hnone
            rw [map_mul, hlift x.1, hlift y.1] at this
            exact hxy this
          have hx := Classical.choose_spec (hsome x)
          have hy := Classical.choose_spec (hsome y)
          change (reesMul (lift x.1).1 (lift y.1).1).val ≠ none at hmul_ne
          rw [reesMul, hx, hy] at hmul_ne
          have hP : brandtP I ((Classical.choose (hsome x)).2.2)
              ((Classical.choose (hsome y)).1) = true := by
            cases h : brandtP I ((Classical.choose (hsome x)).2.2)
                ((Classical.choose (hsome y)).1)
            · simp [h] at hmul_ne
            · rfl
          change (Classical.choose (hsome x)).2.2 = (Classical.choose (hsome y)).1
          exact of_decide_eq_true hP
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨Quotient.lift f hwd, ?_⟩
  intro x
  refine ⟨(Classical.choose (hsome x)).2.1, ?_⟩
  exact Classical.choose_spec (hsome x)

theorem gwalk_lift {I G Q : Type} [DecidableEq I] [Semigroup G] [Semigroup Q]
    {T : Subsemigroup (Rees0 I G I (brandtP I))}
    {φ : T →ₙ* Q} {z : Q}
    (lift : Q → T) (hlift : ∀ q, φ (lift q) = q)
    (ψ : GammaVertex z → I)
    (hψ : ∀ x : Qnz z, ∃ g : G, (lift x.1).1.val = some (ψ (ell z x), g, ψ (rr z x)))
    {u v : GammaVertex z} (w : GWalk z u v) :
    ∃ (t : T) (g : G), t.1.val = some (ψ u, g, ψ v) ∧ φ t = w.prod := by
  induction w with
  | single x =>
    obtain ⟨g, hg⟩ := hψ x
    exact ⟨lift x.1, g, hg, hlift x.1⟩
  | cons x h rest ih =>
    obtain ⟨g1, hg1⟩ := hψ x
    obtain ⟨t_r, gr, htr, hphi_r⟩ := ih
    refine ⟨lift x.1 * t_r, g1 * gr, ?_, ?_⟩
    · change (reesMul (lift x.1).1 t_r.1).val = some (ψ (ell z x), g1 * gr, ψ _)
      rw [reesMul, hg1, htr, h]
      simp [brandtP]
    · rw [map_mul, hlift x.1, hphi_r]; rfl

theorem theorem_2_2_necessity {Q : Type} [Semigroup Q] {z : Q} (hz : IsZero z)
    (hdiv : InDBcomb Q) : BipPathConsistent z := by
  rcases hdiv with ⟨I, _, _, _, T, φ, hsurj⟩
  let lift : Q → T := fun q => Classical.choose (hsurj q)
  have hlift : ∀ q, φ (lift q) = q := fun q => Classical.choose_spec (hsurj q)
  obtain ⟨ψ, hψ⟩ := brandt_vertex_map hsurj hz lift hlift
  intro u v w1 w2
  obtain ⟨t1, ⟨⟩, ht1, hphi1⟩ := gwalk_lift lift hlift ψ hψ w1
  obtain ⟨t2, ⟨⟩, ht2, hphi2⟩ := gwalk_lift lift hlift ψ hψ w2
  have ht : t1 = t2 := by
    apply Subtype.ext; apply Rees0.ext; exact ht1.trans ht2.symm
  rw [← hphi1, ← hphi2, ht]

def brandtSub {Q : Type} [Semigroup Q] (z : Q) [DecidableEq (GammaVertex z)] :
    Subsemigroup (Rees0 (GammaVertex z) Unit (GammaVertex z) (brandtP (GammaVertex z))) where
  carrier := { s | s.val = none ∨
    ∃ (u v : GammaVertex z), s.val = some (u, (), v) ∧ Nonempty (GWalk z u v) }
  mul_mem' := by
    rintro s1 s2 (h1 | ⟨u, v, h1, ⟨w1⟩⟩) (h2 | ⟨v', w, h2, ⟨w2⟩⟩)
    · left; change (reesMul s1 s2).val = none; rw [reesMul, h1]
    · left; change (reesMul s1 s2).val = none; rw [reesMul, h1]
    · left; change (reesMul s1 s2).val = none; rw [reesMul, h1, h2]
    · by_cases hv : v = v'
      · right
        refine ⟨u, w, ?_, ⟨w1.append hv w2⟩⟩
        change (reesMul s1 s2).val = some (u, (), w)
        rw [reesMul, h1, h2]; simp [brandtP, hv]
      · left
        change (reesMul s1 s2).val = none
        rw [reesMul, h1, h2]; simp [brandtP, hv]

noncomputable def brandtPhi {Q : Type} [Semigroup Q] (z : Q) [DecidableEq (GammaVertex z)]
    (t : brandtSub z) : Q :=
  open Classical in
  if h : ∃ (u v : GammaVertex z), t.1.val = some (u, (), v) ∧ Nonempty (GWalk z u v)
  then (Classical.choice (Classical.choose_spec (Classical.choose_spec h)).2).prod
  else z

theorem brandtPhi_eq_walk_prod {Q : Type} [Semigroup Q] {z : Q} [DecidableEq (GammaVertex z)]
    (hbip : BipPathConsistent z) {t : brandtSub z} {u v : GammaVertex z}
    (ht : t.1.val = some (u, (), v)) (w : GWalk z u v) :
    brandtPhi z t = w.prod := by
  classical
  have hex : ∃ (u' v' : GammaVertex z), t.1.val = some (u', (), v') ∧
      Nonempty (GWalk z u' v') := ⟨u, v, ht, ⟨w⟩⟩
  unfold brandtPhi
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hEq := hspec.1.symm.trans ht
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  exact GWalk.prod_eq_of_eq hbip hEq.1 hEq.2.2 _ w

theorem brandtPhi_none {Q : Type} [Semigroup Q] {z : Q} [DecidableEq (GammaVertex z)]
    {t : brandtSub z} (ht : t.1.val = none) :
    brandtPhi z t = z := by
  classical
  unfold brandtPhi
  rw [dite_eq_right]
  rintro ⟨u, v, h, _⟩
  rw [ht] at h
  simp at h

theorem theorem_2_2_sufficiency {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q]
    {z : Q} (hz : IsZero z) (hbip : BipPathConsistent z) : InDBcomb Q := by
  classical
  by_cases hne : Nonempty (Qnz z)
  · obtain ⟨x₀⟩ := hne
    refine ⟨GammaVertex z, Quotient.fintype (gammaSetoid z), ⟨ell z x₀⟩,
      inferInstance, brandtSub z, ?_, ?_⟩
    · refine ⟨brandtPhi z, ?_⟩
      intro t1 t2
      rcases t1.2 with h1 | ⟨u, v, h1, ⟨w1⟩⟩
      · have h12 : (t1 * t2).1.val = none := by
          change (reesMul t1.1 t2.1).val = none; rw [reesMul, h1]
        rw [brandtPhi_none h12, brandtPhi_none h1, (hz _).1]
      · rcases t2.2 with h2 | ⟨v', w, h2, ⟨w2⟩⟩
        · have h12 : (t1 * t2).1.val = none := by
            change (reesMul t1.1 t2.1).val = none; rw [reesMul, h1, h2]
          rw [brandtPhi_none h12, brandtPhi_none h2, (hz _).2]
        · rw [brandtPhi_eq_walk_prod hbip h1 w1, brandtPhi_eq_walk_prod hbip h2 w2]
          by_cases hv : v = v'
          · have h12 : (t1 * t2).1.val = some (u, (), w) := by
              change (reesMul t1.1 t2.1).val = some (u, (), w)
              rw [reesMul, h1, h2]; simp [brandtP, hv]
            rw [brandtPhi_eq_walk_prod hbip h12 (w1.append hv w2), GWalk.prod_append]
          · have h12 : (t1 * t2).1.val = none := by
              change (reesMul t1.1 t2.1).val = none
              rw [reesMul, h1, h2]; simp [brandtP, hv]
            rw [brandtPhi_none h12, GWalk.prod_mul_eq_zero hz w1 w2 hv]
    · intro q
      by_cases hq : q = z
      · refine ⟨⟨⟨none⟩, Or.inl rfl⟩, ?_⟩
        rw [hq]; exact brandtPhi_none rfl
      · let x : Qnz z := ⟨q, hq⟩
        let t : brandtSub z :=
          ⟨⟨some (ell z x, (), rr z x)⟩, Or.inr ⟨ell z x, rr z x, rfl, ⟨.single x⟩⟩⟩
        exact ⟨t, brandtPhi_eq_walk_prod hbip rfl (.single x)⟩
  · -- Trivial 1-element semigroup: Q = {z}
    let T0 : Subsemigroup (Rees0 Unit Unit Unit (brandtP Unit)) :=
      { carrier := {⟨none⟩}
        mul_mem' := by rintro a b rfl rfl; rfl }
    refine ⟨Unit, inferInstance, ⟨()⟩, inferInstance, T0,
      ⟨fun _ => z, fun _ _ => ((hz z).1).symm⟩, ?_⟩
    intro q
    have hqz : q = z := by
      by_contra hq
      exact hne ⟨⟨q, hq⟩⟩
    exact ⟨⟨⟨none⟩, rfl⟩, hqz.symm⟩

theorem theorem_2_2 {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q]
    {z : Q} (hz : IsZero z) :
    InDBcomb Q ↔ BipPathConsistent z :=
  ⟨theorem_2_2_necessity hz, theorem_2_2_sufficiency hz⟩

/-! ## Section 5. Theorem 2.3 Necessity (DCR) and Theorem 3.5 Necessity (C1 & C2) -/

def DCR {Q : Type} [Semigroup Q] [Fintype Q] (z : Q) : Prop :=
  ∀ {i : GammaVertex z} (w : GWalk z i i),
    w.prod ≠ z ∧
    omegaPow w.prod * w.prod = w.prod ∧
    (∀ x : Qnz z, ell z x = i → omegaPow w.prod * x.1 = x.1) ∧
    (∀ x : Qnz z, rr z x = i → x.1 * omegaPow w.prod = x.1)

theorem theorem_2_3_necessity {Q : Type} [Semigroup Q] [Fintype Q]
    {z : Q} (hz : IsZero z) (hdiv : InDBclass Q) : DCR z := by
  classical
  rcases hdiv with ⟨I, G, _, _, _, _, _, T, φ, hsurj⟩
  let lift : Q → T := fun q => Classical.choose (hsurj q)
  have hlift : ∀ q, φ (lift q) = q := fun q => Classical.choose_spec (hsurj q)
  obtain ⟨ψ, hψ⟩ := brandt_vertex_map hsurj hz lift hlift
  intro i w
  obtain ⟨t, g, ht, hphi⟩ := gwalk_lift lift hlift ψ hψ w
  have homega : (omegaPow t).1.val = some (ψ i, 1, ψ i) :=
    rees_omegaPow_diag ht (by simp [brandtP])
  have hleft : ∀ x : Qnz z, ell z x = i → omegaPow w.prod * x.1 = x.1 := by
    intro x hx
    obtain ⟨gx, hgx⟩ := hψ x
    have hmul : omegaPow t * lift x.1 = lift x.1 := by
      apply Subtype.ext; apply Rees0.ext
      change (reesMul (omegaPow t).1 (lift x.1).1).val = (lift x.1).1.val
      rw [reesMul, homega, hgx, hx]; simp [brandtP]
    have h := congrArg φ hmul
    rw [map_mul, map_omegaPow, hphi, hlift x.1] at h
    exact h
  have hright : ∀ x : Qnz z, rr z x = i → x.1 * omegaPow w.prod = x.1 := by
    intro x hx
    obtain ⟨gx, hgx⟩ := hψ x
    have hmul : lift x.1 * omegaPow t = lift x.1 := by
      apply Subtype.ext; apply Rees0.ext
      change (reesMul (lift x.1).1 (omegaPow t).1).val = (lift x.1).1.val
      rw [reesMul, homega, hgx, hx]; simp [brandtP]
    have h := congrArg φ hmul
    rw [map_mul, map_omegaPow, hphi, hlift x.1] at h
    exact h
  have hreg : omegaPow w.prod * w.prod = w.prod := by
    have hmul : omegaPow t * t = t := by
      apply Subtype.ext; apply Rees0.ext
      change (reesMul (omegaPow t).1 t.1).val = t.1.val
      rw [reesMul, homega, ht]; simp [brandtP]
    have h := congrArg φ hmul
    rw [map_mul, map_omegaPow, hphi] at h
    exact h
  have hne : w.prod ≠ z := by
    intro hzero
    obtain ⟨y, hy, _⟩ := w.prod_starts_left
    have h1 := hleft y hy
    rw [hzero, omegaPow_of_idem (hz z).1, (hz y.1).1] at h1
    exact y.2 h1.symm
  exact ⟨hne, hreg, hleft, hright⟩

def C1ClosedRegular {Q : Type} [Semigroup Q] [Fintype Q] (z : Q) : Prop :=
  ∀ {a b : Q} (w : DWalk z a b), b * a ≠ z →
    w.prod ≠ z ∧
    omegaPow w.prod * w.prod = w.prod ∧
    omegaPow w.prod * a = a ∧
    b * omegaPow w.prod = b

inductive IdemCore {Q : Type} [Mul Q] : Q → Prop
  | of_idem {e : Q} (he : e * e = e) : IdemCore e
  | mul {x y : Q} (hx : IdemCore x) (hy : IdemCore y) : IdemCore (x * y)

def C2Aperiodic {Q : Type} [Mul Q] : Prop :=
  ∀ w : Q, IdemCore w → w * w * w = w * w

theorem theorem_3_5_c1_necessity {Q : Type} [Semigroup Q] [Fintype Q]
    {z : Q} (hz : IsZero z) (hdiv : InDRclass Q) : C1ClosedRegular z := by
  classical
  rcases hdiv with ⟨I, Λ, G, _, _, _, _, _, _, P, _, T, φ, hsurj⟩
  let lift : Q → T := fun q => Classical.choose (hsurj q)
  have hlift : ∀ q, φ (lift q) = q := fun q => Classical.choose_spec (hsurj q)
  intro a b w hba
  obtain ⟨t, ia, g, lb, ga, gb, la, ib, ha_val, hb_val, ht, hphi⟩ :=
    dwalk_lift hsurj hz lift hlift w
  have hP : P lb ia = true := by
    have hmul_ne : (lift b * lift a).1.val ≠ none := by
      intro hnone
      have := rees_none_maps_to_zero hsurj hz hnone
      rw [map_mul, hlift b, hlift a] at this
      exact hba this
    change (reesMul (lift b).1 (lift a).1).val ≠ none at hmul_ne
    rw [reesMul, hb_val, ha_val] at hmul_ne
    cases h : P lb ia
    · simp [h] at hmul_ne
    · rfl
  have homega : (omegaPow t).1.val = some (ia, 1, lb) :=
    rees_omegaPow_diag ht hP
  have hreg : omegaPow w.prod * w.prod = w.prod := by
    have hmul : omegaPow t * t = t := by
      apply Subtype.ext; apply Rees0.ext
      change (reesMul (omegaPow t).1 t.1).val = t.1.val
      rw [reesMul, homega, ht]; simp [hP]
    have h := congrArg φ hmul
    rw [map_mul, map_omegaPow, hphi] at h
    exact h
  have hleft : omegaPow w.prod * a = a := by
    have hmul : omegaPow t * lift a = lift a := by
      apply Subtype.ext; apply Rees0.ext
      change (reesMul (omegaPow t).1 (lift a).1).val = (lift a).1.val
      rw [reesMul, homega, ha_val]; simp [hP]
    have h := congrArg φ hmul
    rw [map_mul, map_omegaPow, hphi, hlift a] at h
    exact h
  have hright : b * omegaPow w.prod = b := by
    have hmul : lift b * omegaPow t = lift b := by
      apply Subtype.ext; apply Rees0.ext
      change (reesMul (lift b).1 (omegaPow t).1).val = (lift b).1.val
      rw [reesMul, homega, hb_val]; simp [hP]
    have h := congrArg φ hmul
    rw [map_mul, map_omegaPow, hphi, hlift b] at h
    exact h
  have hne : w.prod ≠ z := by
    intro hzero
    rw [hzero, omegaPow_of_idem (hz z).1, (hz a).1] at hleft
    exact w.fst_ne hleft.symm
  exact ⟨hne, hreg, hleft, hright⟩

theorem theorem_3_5_c2_necessity {Q : Type} [Semigroup Q] [Fintype Q]
    (hdiv : InDRclass Q) : C2Aperiodic (Q := Q) := by
  classical
  rcases hdiv with ⟨I, Λ, G, _, _, _, _, _, _, P, _, T, φ, hsurj⟩
  let HasOneOrNone (t : T) : Prop := t.1.val = none ∨ ∃ i l, t.1.val = some (i, 1, l)
  have hidem : ∀ e : T, e * e = e → HasOneOrNone e := by
    intro e he
    cases hv : e.1.val with
    | none => exact Or.inl hv
    | some p =>
      rcases p with ⟨i, g, l⟩
      have h := congrArg (fun x : T => x.1.val) he
      change (reesMul e.1 e.1).val = e.1.val at h
      rw [reesMul, hv] at h
      cases hP : P l i
      · simp [hP] at h
      · simp only [hP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        have hg : g = 1 := group_idem_eq_one h.2.1
        exact Or.inr ⟨i, l, by rw [hv, hg]⟩
  have hmul_closed : ∀ u v : T, HasOneOrNone u → HasOneOrNone v → HasOneOrNone (u * v) := by
    rintro u v (hu | ⟨i, l, hu⟩) (hv | ⟨j, m, hv⟩)
    · left; change (reesMul u.1 v.1).val = none; rw [reesMul, hu]
    · left; change (reesMul u.1 v.1).val = none; rw [reesMul, hu]
    · left; change (reesMul u.1 v.1).val = none; rw [reesMul, hu, hv]
    · cases hP : P l j
      · left; change (reesMul u.1 v.1).val = none; rw [reesMul, hu, hv]; simp [hP]
      · right; refine ⟨i, m, ?_⟩
        change (reesMul u.1 v.1).val = some (i, 1, m)
        rw [reesMul, hu, hv]; simp [hP]
  have haper : ∀ u : T, HasOneOrNone u → u * u * u = u * u := by
    rintro u (hu | ⟨i, l, hu⟩)
    · apply Subtype.ext; apply Rees0.ext
      change (reesMul (reesMul u.1 u.1) u.1).val = (reesMul u.1 u.1).val
      rw [reesMul, reesMul, hu]
    · apply Subtype.ext; apply Rees0.ext
      change (reesMul (reesMul u.1 u.1) u.1).val = (reesMul u.1 u.1).val
      cases hP : P l i
      · simp [reesMul, hu, hP]
      · simp [reesMul, hu, hP]
  intro w hw
  have hlift_core : ∃ u : T, HasOneOrNone u ∧ φ u = w := by
    induction hw with
    | of_idem he =>
      obtain ⟨x, hx⟩ := hsurj _
      refine ⟨omegaPow x, hidem (omegaPow x) (omegaPow_idem x), ?_⟩
      rw [map_omegaPow, hx, omegaPow_of_idem he]
    | mul _ _ ihx ihy =>
      obtain ⟨u, hu, hfu⟩ := ihx
      obtain ⟨v, hv, hfv⟩ := ihy
      exact ⟨u * v, hmul_closed u v hu hv, by rw [map_mul, hfu, hfv]⟩
  obtain ⟨u, hu, rfl⟩ := hlift_core
  rw [← map_mul, ← map_mul, haper u hu, map_mul]

/-! ## Section 6. Proposition 1.1: Non-Pseudovariety (Sl₂ × Sl₂ ∉ D(R₀₁)) -/

@[ext]
structure Sl2Prod where
  fst : Bool
  snd : Bool
  deriving DecidableEq

instance : Semigroup Sl2Prod where
  mul a b := ⟨a.fst && b.fst, a.snd && b.snd⟩
  mul_assoc a b c := by ext <;> simp [HMul.hMul, Mul.mul, Bool.and_assoc]

instance : Fintype Sl2Prod :=
  Fintype.ofEquiv (Bool × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.fst, s.snd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem proposition_1_1_sl2_prod_not_divisor : ¬ InDRclass Sl2Prod := by
  classical
  rintro ⟨I, Λ, G, _, _, _, _, _, _, P, _, T, φ, hsurj⟩
  let z0 : Sl2Prod := ⟨false, false⟩
  have hz0 : IsZero z0 := fun t => ⟨by ext <;> rfl, by ext <;> simp [z0, HMul.hMul, Mul.mul]⟩
  let e' : Sl2Prod := ⟨true, false⟩
  let f' : Sl2Prod := ⟨true, true⟩
  obtain ⟨tf, htf⟩ := hsurj f'
  obtain ⟨te0, hte0⟩ := hsurj e'
  let f : T := omegaPow tf
  let e : T := omegaPow (f * te0 * f)
  have hf_idem : f * f = f := omegaPow_idem tf
  have he_idem : e * e = e := omegaPow_idem (f * te0 * f)
  have hphi_f : φ f = f' := by
    rw [show f = omegaPow tf from rfl, map_omegaPow, htf]
    exact omegaPow_of_idem (by decide)
  have hphi_e : φ e = e' := by
    rw [show e = omegaPow (f * te0 * f) from rfl, map_omegaPow, map_mul, map_mul, hphi_f, hte0]
    exact omegaPow_of_idem (by decide)
  have hfe : f * e = e := by
    have hpow : ∀ n : ℕ, f * powS (f * te0 * f) n = powS (f * te0 * f) n := by
      intro n
      induction n with
      | zero => simp only [powS, ← mul_assoc, hf_idem]
      | succ n ih => simp only [powS, ← mul_assoc, ih]
    exact hpow _
  have hef : e * f = e := by
    have hpow : ∀ n : ℕ, powS (f * te0 * f) n * f = powS (f * te0 * f) n := by
      intro n
      induction n with
      | zero => simp only [powS, mul_assoc, hf_idem]
      | succ n ih => simp only [powS, mul_assoc, hf_idem]
    exact hpow _
  have hf_ne : f.1.val ≠ none := by
    intro hnone
    have := rees_none_maps_to_zero hsurj hz0 hnone
    rw [hphi_f] at this; exact absurd this (by decide)
  have he_ne : e.1.val ≠ none := by
    intro hnone
    have := rees_none_maps_to_zero hsurj hz0 hnone
    rw [hphi_e] at this; exact absurd this (by decide)
  cases hf_val : f.1.val with
  | none => exact absurd hf_val hf_ne
  | some pf =>
    rcases pf with ⟨i2, g2, l2⟩
    cases he_val : e.1.val with
    | none => exact absurd he_val he_ne
    | some pe =>
      rcases pe with ⟨i1, g1, l1⟩
      have hg2 : g2 = 1 := by
        have h := congrArg (fun x : T => x.1.val) hf_idem
        change (reesMul f.1 f.1).val = f.1.val at h
        rw [reesMul, hf_val] at h
        cases hP : P l2 i2
        · simp [hP] at h
        · simp only [hP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          exact group_idem_eq_one h.2.1
      have hg1 : g1 = 1 := by
        have h := congrArg (fun x : T => x.1.val) he_idem
        change (reesMul e.1 e.1).val = e.1.val at h
        rw [reesMul, he_val] at h
        cases hP : P l1 i1
        · simp [hP] at h
        · simp only [hP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          exact group_idem_eq_one h.2.1
      have hl : l2 = l1 := by
        have h := congrArg (fun x : T => x.1.val) hef
        change (reesMul e.1 f.1).val = e.1.val at h
        rw [reesMul, he_val, hf_val] at h
        cases hP : P l1 i2
        · simp [hP] at h
        · simp only [hP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.2
      have hi : i2 = i1 := by
        have h := congrArg (fun x : T => x.1.val) hfe
        change (reesMul f.1 e.1).val = e.1.val at h
        rw [reesMul, hf_val, he_val] at h
        cases hP : P l2 i1
        · simp [hP] at h
        · simp only [hP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          exact h.1
      have hef_eq : e = f := by
        apply Subtype.ext; apply Rees0.ext
        rw [he_val, hf_val, hi, hl, hg1, hg2]
      have hcontra : e' = f' := by rw [← hphi_e, ← hphi_f, hef_eq]
      exact absurd hcontra (by decide)

end DivisorCore
