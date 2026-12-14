import Mathlib.Divisor.CoreTheorems
import Mathlib.Divisor.ExplicitGroups
import Mathlib.Divisor.ReesSCC

namespace DivisorCore

/-!
# Lemma 3.3 and Theorem 3.5 (Full Iff): General 0-1 Rees Matrix Semigroup Divisors

Self-contained zero-sorry formalization of:

1. Block decomposition of `DWalk` into strictly DAG-ordered SCC blocks (`BlockChain`).
2. `σ`-normal form (`sigmaForm`) and Lemma 3.3 + explicit finite group injectivity
   (`sigmaForm_eq_iff_gdet_eq`) in `Gdet = (∏_α U_α) × Unil`.
3. Theorem 3.5 necessity of (C3) (`theorem_3_5_c3_necessity`) via canonical-representative
   GH squeezing and endpoint anchoring.
4. Theorem 3.5 sufficiency and full iff (`theorem_3_5`).
-/

/-! ## Section 1. List Order Uniqueness and Rees Coordinate Helpers -/

theorem list_eq_of_mem_iff_of_asymm {α : Type*} {R : α → α → Prop}
    (hasymm : ∀ x y, R x y → ¬ R y x) : ∀ {l₁ l₂ : List α},
      l₁.Pairwise R → l₂.Pairwise R → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b _ =>
      have hb : b ∈ ([] : List α) := (hmem b).mpr (List.mem_cons_self ..)
      simp at hb
  | cons a t₁ ih =>
    intro l₂ hp1 hp2 hmem
    cases l₂ with
    | nil =>
      have ha : a ∈ ([] : List α) := (hmem a).mp (List.mem_cons_self ..)
      simp at ha
    | cons b t₂ =>
      obtain ⟨ha1, ht1⟩ := List.pairwise_cons.mp hp1
      obtain ⟨hb2, ht2⟩ := List.pairwise_cons.mp hp2
      have hab : a = b := by
        by_contra hne
        have ha_in_t2 : a ∈ t₂ := by
          rcases List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..)) with h | h
          · exact absurd h hne
          · exact h
        have hb_in_t1 : b ∈ t₁ := by
          rcases List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..)) with h | h
          · exact absurd h.symm hne
          · exact h
        exact hasymm a b (ha1 b hb_in_t1) (hb2 a ha_in_t2)
      subst hab
      have ha_not_t1 : a ∉ t₁ := fun h => hasymm a a (ha1 a h) (ha1 a h)
      have ha_not_t2 : a ∉ t₂ := fun h => hasymm a a (hb2 a h) (hb2 a h)
      have hsub : ∀ x, x ∈ t₁ ↔ x ∈ t₂ := by
        intro x
        constructor
        · intro hx
          have hne : x ≠ a := fun h => ha_not_t1 (h ▸ hx)
          rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with h | h
          · exact absurd h hne
          · exact h
        · intro hx
          have hne : x ≠ a := fun h => ha_not_t2 (h ▸ hx)
          rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with h | h
          · exact absurd h hne
          · exact h
      rw [ih ht1 ht2 hsub]

section ReesCoordHelpers

variable {Q : Type} [Semigroup Q] {z : Q} {α : DNontrivSCC z}

noncomputable def reesCoord (R : ReesRep z α) {x : Qnz z} (hx : InJ α x) :
    R.I × R.H × R.Λ :=
  let h1 := R.toQ_surj hx
  let i := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let g := Classical.choose h2
  let l := Classical.choose (Classical.choose_spec h2)
  (i, g, l)

theorem reesCoord_spec (R : ReesRep z α) {x : Qnz z} (hx : InJ α x) :
    R.toQ ⟨some (reesCoord R hx)⟩ = x.1 := by
  unfold reesCoord
  exact Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (R.toQ_surj hx)))

theorem reesCoord_eq_of_toQ (R : ReesRep z α) {x : Qnz z} (hx : InJ α x)
    {i : R.I} {h : R.H} {l : R.Λ} (heq : R.toQ ⟨some (i, h, l)⟩ = x.1) :
    reesCoord R hx = (i, h, l) := by
  obtain ⟨hi, hh, hl⟩ := R.toQ_inj ((reesCoord_spec R hx).trans heq.symm)
  exact Prod.ext hi (Prod.ext hh hl)

theorem reesRep_left_factor (R : ReesRep z α) {i₁ i₂ : R.I} {h₁ h₂ : R.H}
    {l : R.Λ} :
    ∃ u : Q, u * R.toQ ⟨some (i₁, h₁, l)⟩ = R.toQ ⟨some (i₂, h₂, l)⟩ := by
  obtain ⟨l₀, hl₀⟩ := R.P_reg.2 i₁
  refine ⟨R.toQ ⟨some (i₂, h₂ * h₁⁻¹, l₀)⟩, ?_⟩
  rw [reesRep_mul_some_true hl₀, inv_mul_cancel_right]

theorem reesRep_right_factor (R : ReesRep z α) {i : R.I} {h₁ h₂ : R.H}
    {l₁ l₂ : R.Λ} :
    ∃ v : Q, R.toQ ⟨some (i, h₁, l₁)⟩ * v = R.toQ ⟨some (i, h₂, l₂)⟩ := by
  obtain ⟨i₀, hi₀⟩ := R.P_reg.1 l₁
  refine ⟨R.toQ ⟨some (i₀, h₁⁻¹ * h₂, l₂)⟩, ?_⟩
  rw [reesRep_mul_some_true hi₀, mul_inv_cancel_left]

noncomputable def repCompI (R : ReesRep z α) (κ : GHComp R.P) : R.I :=
  match Quotient.out κ with
  | Sum.inl i => i
  | Sum.inr l => Classical.choose (R.P_reg.1 l)

theorem repCompI_spec (R : ReesRep z α) (κ : GHComp R.P) :
    ghComp R.P (Sum.inl (repCompI R κ)) = κ := by
  unfold repCompI
  have hout : ghComp R.P (Quotient.out κ) = κ := Quotient.out_eq κ
  cases h : Quotient.out κ with
  | inl i =>
    rw [h] at hout
    exact hout
  | inr l =>
    rw [h] at hout
    have hp : R.P l (Classical.choose (R.P_reg.1 l)) = true :=
      Classical.choose_spec (R.P_reg.1 l)
    exact (ghComp_eq_of_P hp).symm.trans hout

noncomputable def repCompL (R : ReesRep z α) (κ : GHComp R.P) : R.Λ :=
  match Quotient.out κ with
  | Sum.inl i => Classical.choose (R.P_reg.2 i)
  | Sum.inr l => l

theorem repCompL_spec (R : ReesRep z α) (κ : GHComp R.P) :
    ghComp R.P (Sum.inr (repCompL R κ)) = κ := by
  unfold repCompL
  have hout : ghComp R.P (Quotient.out κ) = κ := Quotient.out_eq κ
  cases h : Quotient.out κ with
  | inl i =>
    rw [h] at hout
    have hp : R.P (Classical.choose (R.P_reg.2 i)) i = true :=
      Classical.choose_spec (R.P_reg.2 i)
    exact (ghComp_eq_of_P hp).trans hout
  | inr l =>
    rw [h] at hout
    exact hout

theorem inJ_of_cons_right {x y b : Q} (hx : x ≠ z) (hxy : x * y ≠ z)
    (rest : DWalk z y b) (ha : InJ α ⟨x, hx⟩) (hb : InJ α ⟨b, rest.snd_ne⟩) :
    InJ α ⟨y, rest.fst_ne⟩ := by
  cases rest with
  | single _ _ => exact hb
  | cons hy hyz rest2 =>
    rename_i y'
    exact inJ_of_between ha hb (DReach1.of_mul hxy)
      ⟨⟨y', rest2.fst_ne⟩, hyz, ⟨rest2⟩⟩

end ReesCoordHelpers

/-! ## Section 2. Strictly DAG-Ordered SCC Block Decomposition (`BlockChain`) -/

section BlockDecomp

variable {Q : Type} [Semigroup Q]

def DSCCStrict (z : Q) (C₁ C₂ : DSCC z) : Prop :=
  C₁ ≠ C₂ ∧ ∃ x y : Qnz z, dSCCMk z x = C₁ ∧ dSCCMk z y = C₂ ∧ DReach1 z x y

theorem dsccStrict_trans {z : Q} {C₁ C₂ C₃ : DSCC z}
    (h12 : DSCCStrict z C₁ C₂) (h23 : DSCCStrict z C₂ C₃) :
    DSCCStrict z C₁ C₃ := by
  rcases h12 with ⟨hne12, x₁, y₁, hx₁, hy₁, hr12⟩
  rcases h23 with ⟨_, x₂, y₂, hx₂, hy₂, hr23⟩
  have hmid : DReach1 z x₁ y₂ := by
    rcases dSCCMk_eq_iff.mp (hy₁.trans hx₂.symm) with rfl | ⟨h1, _⟩
    · exact hr12.trans hr23
    · exact (hr12.trans h1).trans hr23
  refine ⟨?_, x₁, y₂, hx₁, hy₂, hmid⟩
  intro h13
  apply hne12
  have hback : DReach1 z y₁ x₁ := by
    have h2 : DReach1 z y₁ y₂ := by
      rcases dSCCMk_eq_iff.mp (hy₁.trans hx₂.symm) with rfl | ⟨h1, _⟩
      · exact hr23
      · exact h1.trans hr23
    rcases dSCCMk_eq_iff.mp (hy₂.trans (h13.symm.trans hx₁.symm)) with rfl | ⟨h3, _⟩
    · exact h2
    · exact h2.trans h3
  exact hx₁.symm.trans ((dSCCMk_eq_iff.mpr (Or.inr ⟨hr12, hback⟩)).trans hy₁)

theorem dsccStrict_asymm {z : Q} (C₁ C₂ : DSCC z)
    (h12 : DSCCStrict z C₁ C₂) (h21 : DSCCStrict z C₂ C₁) : False :=
  (dsccStrict_trans h12 h21).1 rfl

inductive DBlock (z : Q) : Q → Q → Type
  | nilElt (n : DNnil z) : DBlock z n.1.1 n.1.1
  | intraSCC (α : DNontrivSCC z) {a b : Q} (w : DWalk z a b)
      (ha : InJ α ⟨a, w.fst_ne⟩) (hb : InJ α ⟨b, w.snd_ne⟩) : DBlock z a b

def DBlock.fst_ne {z a b : Q} : DBlock z a b → a ≠ z
  | .nilElt n => n.1.2
  | .intraSCC _ w _ _ => w.fst_ne

def DBlock.snd_ne {z a b : Q} : DBlock z a b → b ≠ z
  | .nilElt n => n.1.2
  | .intraSCC _ w _ _ => w.snd_ne

def DBlock.scc {z a b : Q} : DBlock z a b → DSCC z
  | .nilElt n => dSCCMk z n.1
  | .intraSCC α _ _ _ => α.1

theorem DBlock.scc_fst {z a b : Q} (B : DBlock z a b) :
    dSCCMk z ⟨a, B.fst_ne⟩ = B.scc := by
  cases B with
  | nilElt _ => rfl
  | intraSCC _ _ ha _ => exact ha

theorem DBlock.scc_snd {z a b : Q} (B : DBlock z a b) :
    dSCCMk z ⟨b, B.snd_ne⟩ = B.scc := by
  cases B with
  | nilElt _ => rfl
  | intraSCC _ _ _ hb => exact hb

def DBlock.dwalk {z a b : Q} : DBlock z a b → DWalk z a b
  | .nilElt n => .single n.1.1 n.1.2
  | .intraSCC _ w _ _ => w

def DBlock.prod {z a b : Q} (B : DBlock z a b) : Q := B.dwalk.prod

inductive BlockChain (z : Q) : Q → Q → Type
  | single {a b : Q} (B : DBlock z a b) : BlockChain z a b
  | cons {a b c d : Q} (B : DBlock z a b) (hc : c ≠ z) (hbc : b * c ≠ z)
      (hdiff : B.scc ≠ dSCCMk z ⟨c, hc⟩) (rest : BlockChain z c d) : BlockChain z a d

def BlockChain.fst_ne {z a b : Q} : BlockChain z a b → a ≠ z
  | .single B => B.fst_ne
  | .cons B _ _ _ _ => B.fst_ne

def BlockChain.snd_ne {z a b : Q} : BlockChain z a b → b ≠ z
  | .single B => B.snd_ne
  | .cons _ _ _ _ rest => rest.snd_ne

def BlockChain.toDWalk {z a b : Q} : BlockChain z a b → DWalk z a b
  | .single B => B.dwalk
  | .cons B _ hbc _ rest => B.dwalk.append hbc rest.toDWalk

def BlockChain.prod {z a b : Q} (bc : BlockChain z a b) : Q := bc.toDWalk.prod

theorem BlockChain.prod_cons {z a b c d : Q} (B : DBlock z a b) (hc : c ≠ z)
    (hbc : b * c ≠ z) (hdiff : B.scc ≠ dSCCMk z ⟨c, hc⟩)
    (rest : BlockChain z c d) :
    (BlockChain.cons B hc hbc hdiff rest).prod = B.prod * rest.prod :=
  DWalk.prod_append B.dwalk hbc rest.toDWalk

def BlockChain.sccList {z a b : Q} : BlockChain z a b → List (DSCC z)
  | .single B => [B.scc]
  | .cons B _ _ _ rest => B.scc :: rest.sccList

theorem BlockChain.sccList_head {z a b : Q} (bc : BlockChain z a b) :
    ∃ t, bc.sccList = dSCCMk z ⟨a, bc.fst_ne⟩ :: t := by
  cases bc with
  | single B => exact ⟨[], by simp [BlockChain.sccList, B.scc_fst]⟩
  | cons B _ _ _ rest =>
    exact ⟨rest.sccList, by simp [BlockChain.sccList, B.scc_fst]⟩

theorem BlockChain.sccList_pairwise {z a b : Q} (bc : BlockChain z a b) :
    bc.sccList.Pairwise (DSCCStrict z) := by
  induction bc with
  | single B => exact List.pairwise_singleton _ _
  | cons B hc hbc hdiff rest ih =>
    obtain ⟨t, ht⟩ := rest.sccList_head
    have hstrict0 : DSCCStrict z B.scc (dSCCMk z ⟨_, hc⟩) :=
      ⟨hdiff, ⟨_, B.snd_ne⟩, ⟨_, hc⟩, B.scc_snd, rfl, DReach1.of_mul hbc⟩
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro C hC
    rw [ht] at ih hC
    rcases List.mem_cons.mp hC with rfl | hCt
    · exact hstrict0
    · exact dsccStrict_trans hstrict0 ((List.pairwise_cons.mp ih).1 C hCt)

theorem nil_sameSCC_mul_impossible {z x : Q} (hx : x ≠ z) (n : DNnil z)
    (hxn : x * n.1.1 ≠ z) (hs : dSCCMk z ⟨x, hx⟩ = dSCCMk z n.1) : False := by
  rcases dSCCMk_eq_iff.mp hs with heq | ⟨_, hnx⟩
  · have hEq : x = n.1.1 := congrArg Subtype.val heq
    exact n.2 (DReach1.of_mul (hEq ▸ hxn))
  · exact n.2 (hnx.trans (DReach1.of_mul hxn))

def BlockChain.prependSame {z a b : Q} (x : Q) (hx : x ≠ z) (hxa : x * a ≠ z)
    (bc : BlockChain z a b) (hs : dSCCMk z ⟨x, hx⟩ = dSCCMk z ⟨a, bc.fst_ne⟩) :
    BlockChain z x b :=
  match bc with
  | .single (.nilElt n) => False.elim (nil_sameSCC_mul_impossible hx n hxa hs)
  | .single (.intraSCC α w ha hb) =>
    .single (.intraSCC α (.cons hx hxa w) (hs.trans ha) hb)
  | .cons (.nilElt n) _ _ _ _ =>
    False.elim (nil_sameSCC_mul_impossible hx n hxa hs)
  | .cons (.intraSCC α w ha hb) hc hbc hdiff rest =>
    .cons (.intraSCC α (.cons hx hxa w) (hs.trans ha) hb) hc hbc hdiff rest

theorem BlockChain.prependSame_toDWalk {z a b : Q} (x : Q) (hx : x ≠ z)
    (hxa : x * a ≠ z) (bc : BlockChain z a b)
    (hs : dSCCMk z ⟨x, hx⟩ = dSCCMk z ⟨a, bc.fst_ne⟩) :
    (bc.prependSame x hx hxa hs).toDWalk = .cons hx hxa bc.toDWalk := by
  cases bc with
  | single B =>
    cases B with
    | nilElt n => exact False.elim (nil_sameSCC_mul_impossible hx n hxa hs)
    | intraSCC _ _ _ _ => rfl
  | cons B _ _ _ _ =>
    cases B with
    | nilElt n => exact False.elim (nil_sameSCC_mul_impossible hx n hxa hs)
    | intraSCC _ _ _ _ => rfl

noncomputable def singletonBlock {z : Q} (x : Q) (hx : x ≠ z) : DBlock z x x :=
  open Classical in
  if h : DReach1 z ⟨x, hx⟩ ⟨x, hx⟩ then
    .intraSCC ⟨dSCCMk z ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl, h⟩⟩ (.single x hx) rfl rfl
  else
    .nilElt ⟨⟨x, hx⟩, h⟩

theorem singletonBlock_dwalk {z : Q} (x : Q) (hx : x ≠ z) :
    (singletonBlock x hx).dwalk = .single x hx := by
  classical
  unfold singletonBlock
  split_ifs <;> rfl

noncomputable def toBlockChain {z a b : Q} : DWalk z a b → BlockChain z a b
  | .single x hx => .single (singletonBlock x hx)
  | .cons hx hxy rest =>
    open Classical in
    let bc := toBlockChain rest
    if hs : dSCCMk z ⟨_, hx⟩ = dSCCMk z ⟨_, bc.fst_ne⟩ then
      bc.prependSame _ hx hxy hs
    else
      .cons (singletonBlock _ hx) bc.fst_ne hxy
        (by rw [← (singletonBlock _ hx).scc_fst]; exact hs) bc

theorem toBlockChain_toDWalk {z a b : Q} (w : DWalk z a b) :
    (toBlockChain w).toDWalk = w := by
  classical
  induction w with
  | single x hx => exact singletonBlock_dwalk x hx
  | cons hx hxy rest ih =>
    unfold toBlockChain
    dsimp only
    split_ifs with hs
    · rw [BlockChain.prependSame_toDWalk, ih]
    · change (singletonBlock _ hx).dwalk.append hxy (toBlockChain rest).toDWalk = _
      rw [singletonBlock_dwalk, ih]
      rfl

theorem toBlockChain_prod {z a b : Q} (w : DWalk z a b) :
    (toBlockChain w).prod = w.prod :=
  congrArg DWalk.prod (toBlockChain_toDWalk w)

end BlockDecomp

/-! ## Section 3. `σ`-Normal Form, `Gdet`, and Lemma 3.3 (`sigmaForm_eq_iff_gdet_eq`) -/

section NormalFormAndGdet

variable {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q] {z : Q}

def dwalkMap {Γ : Type} [Mul Γ] (g : Qnz z → Γ) : ∀ {a b : Q}, DWalk z a b → Γ
  | _, _, .single x hx => g ⟨x, hx⟩
  | _, _, .cons hx _ rest => g ⟨_, hx⟩ * dwalkMap g rest

theorem dwalkMap_append {Γ : Type} [Semigroup Γ] (g : Qnz z → Γ) {a b c d : Q}
    (w1 : DWalk z a b) (hbc : b * c ≠ z) (w2 : DWalk z c d) :
    dwalkMap g (w1.append hbc w2) = dwalkMap g w1 * dwalkMap g w2 := by
  induction w1 with
  | single _ _ => rfl
  | cons _ _ rest ih => simp only [DWalk.append, dwalkMap, ih, mul_assoc]

noncomputable local instance instFintypeGHComp {I Λ : Type} [Fintype I] [Fintype Λ]
    (P : Λ → I → Bool) : Fintype (GHComp P) := by
  classical
  exact Quotient.fintype (ghSetoid P)

noncomputable local instance instDecEqGHComp {I Λ : Type} (P : Λ → I → Bool) :
    DecidableEq (GHComp P) :=
  Classical.decEq _

noncomputable local instance instFintypeDSCC : Fintype (DSCC z) := by
  classical
  exact Quotient.fintype (dSCCSetoid z)

noncomputable local instance instFintypeDNontrivSCC : Fintype (DNontrivSCC z) := by
  classical
  exact inferInstance

noncomputable local instance instDecEqDNontrivSCC : DecidableEq (DNontrivSCC z) := by
  classical
  exact inferInstance

noncomputable local instance instFintypeDNnil : Fintype (DNnil z) := by
  classical
  exact inferInstance

noncomputable local instance instDecEqDNnil : DecidableEq (DNnil z) := by
  classical
  exact inferInstance

noncomputable local instance instUnilDNnil : Group (Unil (nodupFinset (DNnil z))) :=
  unilGroup (nodupFinset_closed (DNnil z))

/-- The explicit finite host group `G_det = (∏_α U_α) × Unil`. -/
abbrev Gdet (R : ∀ α : DNontrivSCC z, ReesRep z α) :=
  (∀ α : DNontrivSCC z, UAlpha (R α).H (GHComp (R α).P)) ×
    Unil (nodupFinset (DNnil z))

noncomputable def gdetEdge (R : ∀ α : DNontrivSCC z, ReesRep z α) (x : Qnz z) : Gdet R := by
  classical
  exact
    if h : DReach1 z x x then
      let α : DNontrivSCC z := ⟨dSCCMk z x, ⟨x, rfl, h⟩⟩
      let c := reesCoord (R α) (x := x) rfl
      (Function.update 1 α
        (uAlphaEnc (ghComp (R α).P (Sum.inl c.1)) c.2.1
          (ghComp (R α).P (Sum.inr c.2.2))), 1)
    else
      (1, unilGen ⟨x, h⟩)

theorem gdetEdge_inJ (R : ∀ α : DNontrivSCC z, ReesRep z α) {α : DNontrivSCC z}
    {x : Qnz z} (hx : InJ α x) :
    let c := reesCoord (R α) hx
    gdetEdge R x =
      (Function.update
        (1 : ∀ β : DNontrivSCC z, UAlpha (R β).H (GHComp (R β).P)) α
        (uAlphaEnc (ghComp (R α).P (Sum.inl c.1)) c.2.1
          (ghComp (R α).P (Sum.inr c.2.2))), 1) := by
  classical
  have hreach : DReach1 z x x := inJ_reach1 hx hx
  have hα : (⟨dSCCMk z x, ⟨x, rfl, hreach⟩⟩ : DNontrivSCC z) = α := Subtype.ext hx
  unfold gdetEdge
  rw [dite_eq_left hreach]
  cases hα
  rfl

theorem gdetEdge_nil (R : ∀ α : DNontrivSCC z, ReesRep z α) (n : DNnil z) :
    gdetEdge R n.1 = (1, unilGen n) := by
  classical
  unfold gdetEdge
  rw [dite_eq_right n.2]

/-- Collapse of an intra-SCC `DWalk` both in `Q` and in `Gdet R`. -/
theorem dwalk_intra_collapse (R : ∀ α : DNontrivSCC z, ReesRep z α) {α : DNontrivSCC z}
    {a b : Q} (w : DWalk z a b) (ha : InJ α ⟨a, w.fst_ne⟩)
    (hb : InJ α ⟨b, w.snd_ne⟩) :
    ∃ hW : (R α).H,
      let ca := reesCoord (R α) ha
      let cb := reesCoord (R α) hb
      w.prod = (R α).toQ ⟨some (ca.1, hW, cb.2.2)⟩ ∧
        (dwalkMap (gdetEdge R) w).1 α =
          uAlphaEnc (ghComp (R α).P (Sum.inl ca.1)) hW
            (ghComp (R α).P (Sum.inr cb.2.2)) ∧
        (∀ β : DNontrivSCC z, β ≠ α → (dwalkMap (gdetEdge R) w).1 β = 1) ∧
        (dwalkMap (gdetEdge R) w).2 = 1 := by
  classical
  induction w with
  | single x hx =>
    let c := reesCoord (R α) ha
    refine ⟨c.2.1, (reesCoord_spec (R α) ha).symm, ?_, ?_, ?_⟩
    · change (gdetEdge R ⟨x, hx⟩).1 α = _
      rw [gdetEdge_inJ R ha]
      simp [c]
    · intro β hβ
      change (gdetEdge R ⟨x, hx⟩).1 β = 1
      rw [gdetEdge_inJ R ha]
      simp [Function.update_of_ne hβ]
    · change (gdetEdge R ⟨x, hx⟩).2 = 1
      rw [gdetEdge_inJ R ha]
  | cons hx hxy rest ih =>
    rename_i x y d
    have hy : InJ α ⟨y, rest.fst_ne⟩ := inJ_of_cons_right hx hxy rest ha hb
    obtain ⟨hR, hprodR, hgamR, hothR, hsndR⟩ := ih hy hb
    let cx := reesCoord (R α) ha
    let cy := reesCoord (R α) hy
    let cd := reesCoord (R α) hb
    have hP : (R α).P cx.2.2 cy.1 = true := by
      cases hp : (R α).P cx.2.2 cy.1
      · exfalso
        have hzero : x * y = z := by
          have hxeq : x = (R α).toQ ⟨some (reesCoord (R α) ha)⟩ := by
            simpa using (reesCoord_spec (R α) ha).symm
          have hyeq : y = (R α).toQ ⟨some (reesCoord (R α) hy)⟩ := by
            simpa using (reesCoord_spec (R α) hy).symm
          have hmain : (R α).toQ ⟨some (reesCoord (R α) ha)⟩ *
              (R α).toQ ⟨some (reesCoord (R α) hy)⟩ = z := by
            simpa using reesRep_mul_some_false (R := R α)
              (i := cx.1) (j := cy.1) (h := cx.2.1) (k := cy.2.1)
              (l := cx.2.2) (m := cy.2.2) hp
          simpa [hxeq.symm, hyeq.symm] using hmain
        exact hxy hzero
      · rfl
    refine ⟨cx.2.1 * hR, ?_, ?_, ?_, ?_⟩
    · change x * rest.prod = (R α).toQ ⟨some (cx.1, cx.2.1 * hR, cd.2.2)⟩
      have hxeq : x = (R α).toQ ⟨some (reesCoord (R α) ha)⟩ := by
        simpa using (reesCoord_spec (R α) ha).symm
      rw [hxeq, hprodR, reesRep_mul_some_true hP]
    · change (gdetEdge R ⟨x, hx⟩).1 α * (dwalkMap (gdetEdge R) rest).1 α = _
      rw [gdetEdge_inJ R ha]
      dsimp only
      rw [Function.update_self, hgamR]
      rw [ghComp_eq_of_P hP, uAlphaEnc_mul]
    · intro β hβ
      change (gdetEdge R ⟨x, hx⟩).1 β * (dwalkMap (gdetEdge R) rest).1 β = 1
      rw [gdetEdge_inJ R ha]
      dsimp only
      rw [Function.update_of_ne hβ, hothR β hβ]
      simp
    · change (gdetEdge R ⟨x, hx⟩).2 * (dwalkMap (gdetEdge R) rest).2 = 1
      rw [gdetEdge_inJ R ha, hsndR]
      simp

/-- Non-computable extraction of the block group coordinate `h_B ∈ (R α).H`. -/
noncomputable def intraGrpCoord (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {α : DNontrivSCC z} {a b : Q} (w : DWalk z a b)
    (ha : InJ α ⟨a, w.fst_ne⟩) (hb : InJ α ⟨b, w.snd_ne⟩) : (R α).H :=
  Classical.choose (dwalk_intra_collapse R w ha hb)

theorem intraGrpCoord_spec (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {α : DNontrivSCC z} {a b : Q} (w : DWalk z a b)
    (ha : InJ α ⟨a, w.fst_ne⟩) (hb : InJ α ⟨b, w.snd_ne⟩) :
    let ca := reesCoord (R α) ha
    let cb := reesCoord (R α) hb
    let hW := intraGrpCoord R w ha hb
    w.prod = (R α).toQ ⟨some (ca.1, hW, cb.2.2)⟩ ∧
      (dwalkMap (gdetEdge R) w).1 α =
        uAlphaEnc (ghComp (R α).P (Sum.inl ca.1)) hW
          (ghComp (R α).P (Sum.inr cb.2.2)) ∧
      (∀ β : DNontrivSCC z, β ≠ α → (dwalkMap (gdetEdge R) w).1 β = 1) ∧
      (dwalkMap (gdetEdge R) w).2 = 1 :=
  Classical.choose_spec (dwalk_intra_collapse R w ha hb)

/-- Signature items of the `σ`-normal form (Lemma 3.3). -/
inductive SigItem (R : ∀ α : DNontrivSCC z, ReesRep z α) where
  | nil (n : DNnil z) : SigItem R
  | act (α : DNontrivSCC z) (κ₁ : GHComp (R α).P) (h : (R α).H)
      (κ₂ : GHComp (R α).P) : SigItem R

def SigItem.scc {R : ∀ α : DNontrivSCC z, ReesRep z α} : SigItem R → DSCC z
  | .nil n => dSCCMk z n.1
  | .act α _ _ _ => α.1

noncomputable def DBlock.sigList (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} : DBlock z a b → List (SigItem R)
  | .nilElt n => [.nil n]
  | .intraSCC α w ha hb =>
    open Classical in
    let κ₁ := ghComp (R α).P (Sum.inl (reesCoord (R α) ha).1)
    let κ₂ := ghComp (R α).P (Sum.inr (reesCoord (R α) hb).2.2)
    let hW := intraGrpCoord R w ha hb
    if hW = 1 ∧ κ₁ = κ₂ then [] else [.act α κ₁ hW κ₂]

noncomputable def BlockChain.sigmaForm (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} : BlockChain z a b → List (SigItem R)
  | .single B => B.sigList R
  | .cons B _ _ _ rest => B.sigList R ++ rest.sigmaForm R

noncomputable def sigmaForm (R : ∀ α : DNontrivSCC z, ReesRep z α) {a b : Q}
    (w : DWalk z a b) : List (SigItem R) :=
  (toBlockChain w).sigmaForm R

def extractNil {R : ∀ α : DNontrivSCC z, ReesRep z α} : List (SigItem R) → List (DNnil z)
  | [] => []
  | .nil n :: t => n :: extractNil t
  | .act _ _ _ _ :: t => extractNil t

theorem extractNil_append {R : ∀ α : DNontrivSCC z, ReesRep z α}
    (l₁ l₂ : List (SigItem R)) :
    extractNil (l₁ ++ l₂) = extractNil l₁ ++ extractNil l₂ := by
  induction l₁ with
  | nil => rfl
  | cons s t ih => cases s <;> simp [extractNil, ih]

theorem mem_extractNil_iff {R : ∀ α : DNontrivSCC z, ReesRep z α}
    {l : List (SigItem R)} {n : DNnil z} :
    n ∈ extractNil l ↔ SigItem.nil n ∈ l := by
  induction l with
  | nil => simp [extractNil]
  | cons s t ih =>
    cases s with
    | nil m => simp [extractNil, ih]
    | act _ _ _ _ => simp [extractNil, ih]

theorem dblock_sigList_scc_subset (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} (B : DBlock z a b) {s : SigItem R} (hs : s ∈ B.sigList R) :
    s.scc = B.scc := by
  classical
  cases B with
  | nilElt n =>
    simp only [DBlock.sigList, List.mem_singleton] at hs
    rw [hs]
    rfl
  | intraSCC α w ha hb =>
    simp only [DBlock.sigList] at hs
    split_ifs at hs
    · simp at hs
    · simp only [List.mem_singleton] at hs
      rw [hs]
      rfl

theorem blockChain_sigmaForm_scc_mem (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} (bc : BlockChain z a b) {s : SigItem R} (hs : s ∈ bc.sigmaForm R) :
    s.scc ∈ bc.sccList := by
  induction bc with
  | single B =>
    simp only [BlockChain.sccList, List.mem_singleton]
    exact dblock_sigList_scc_subset R B hs
  | cons B _ _ _ rest ih =>
    rcases List.mem_append.mp hs with h1 | h2
    · rw [dblock_sigList_scc_subset R B h1]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h2)

theorem blockChain_sigmaForm_pairwise (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} (bc : BlockChain z a b) :
    (bc.sigmaForm R).Pairwise (fun s₁ s₂ => DSCCStrict z s₁.scc s₂.scc) := by
  have hp := bc.sccList_pairwise
  induction bc with
  | single B =>
    classical
    cases B with
    | nilElt _ => exact List.pairwise_singleton _ _
    | intraSCC _ _ _ _ =>
      simp only [BlockChain.sigmaForm, DBlock.sigList]
      split_ifs
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
  | cons B hc hbc hdiff rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    have ih' := ih htail
    have hB : (B.sigList R).Pairwise (fun s₁ s₂ => DSCCStrict z s₁.scc s₂.scc) := by
      classical
      cases B with
      | nilElt _ => exact List.pairwise_singleton _ _
      | intraSCC _ _ _ _ =>
        simp only [DBlock.sigList]
        split_ifs
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
    refine List.pairwise_append.mpr ⟨hB, ih', ?_⟩
    intro s₁ hs₁ s₂ hs₂
    rw [dblock_sigList_scc_subset R B hs₁]
    exact hhead s₂.scc (blockChain_sigmaForm_scc_mem R rest hs₂)

theorem blockChain_extractNil_nodup (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} (bc : BlockChain z a b) : (extractNil (bc.sigmaForm R)).Nodup := by
  have hp := blockChain_sigmaForm_pairwise R bc
  suffices ∀ l : List (SigItem R),
      l.Pairwise (fun s₁ s₂ => DSCCStrict z s₁.scc s₂.scc) →
        (extractNil l).Nodup from this _ hp
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons s t ih =>
    intro h
    obtain ⟨hs, ht⟩ := List.pairwise_cons.mp h
    cases s with
    | act _ _ _ _ => exact ih ht
    | nil n =>
      refine List.nodup_cons.mpr ⟨?_, ih ht⟩
      intro hn
      have hmem : SigItem.nil n ∈ t := mem_extractNil_iff.mp hn
      exact (hs _ hmem).1 rfl

theorem blockChain_gdet_snd (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} (bc : BlockChain z a b) :
    (dwalkMap (gdetEdge R) bc.toDWalk).2 =
      ((extractNil (bc.sigmaForm R)).map (unilGen (L := nodupFinset (DNnil z)))).prod := by
  classical
  induction bc with
  | single B =>
    cases B with
    | nilElt n =>
      change (gdetEdge R n.1).2 = _
      rw [gdetEdge_nil]
      simp [BlockChain.sigmaForm, DBlock.sigList, extractNil]
    | intraSCC α w ha hb =>
      obtain ⟨_, _, _, hsnd⟩ := intraGrpCoord_spec R w ha hb
      rw [show (BlockChain.single (DBlock.intraSCC α w ha hb)).toDWalk = w from rfl, hsnd]
      simp only [BlockChain.sigmaForm, DBlock.sigList]
      split_ifs <;> rfl
  | cons B hc hbc hdiff rest ih =>
    change (dwalkMap (gdetEdge R) (B.dwalk.append hbc rest.toDWalk)).2 = _
    rw [dwalkMap_append]
    change (dwalkMap (gdetEdge R) B.dwalk).2 *
      (dwalkMap (gdetEdge R) rest.toDWalk).2 = _
    rw [ih, BlockChain.sigmaForm, extractNil_append, List.map_append, List.prod_append]
    congr 1
    cases B with
    | nilElt n =>
      change (gdetEdge R n.1).2 = _
      rw [gdetEdge_nil]
      simp [DBlock.sigList, extractNil]
    | intraSCC α w ha hb =>
      obtain ⟨_, _, _, hsnd⟩ := intraGrpCoord_spec R w ha hb
      rw [show (DBlock.intraSCC α w ha hb).dwalk = w from rfl, hsnd]
      simp only [DBlock.sigList]
      split_ifs <;> rfl

theorem blockChain_gdet_fst_of_not_mem (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} (bc : BlockChain z a b) (α : DNontrivSCC z) (hnot : α.1 ∉ bc.sccList) :
    (dwalkMap (gdetEdge R) bc.toDWalk).1 α = 1 := by
  induction bc with
  | single B =>
    have hne : α.1 ≠ B.scc := fun h => hnot (List.mem_singleton.mpr h)
    cases B with
    | nilElt n =>
      change (gdetEdge R n.1).1 α = 1
      rw [gdetEdge_nil]
      rfl
    | intraSCC β w ha hb =>
      obtain ⟨_, _, hoth, _⟩ := intraGrpCoord_spec R w ha hb
      exact hoth α (fun h => hne (congrArg Subtype.val h))
  | cons B hc hbc hdiff rest ih =>
    have hne : α.1 ≠ B.scc := fun h => hnot (by rw [h]; exact List.mem_cons_self ..)
    have hnotR : α.1 ∉ rest.sccList := fun h => hnot (List.mem_cons_of_mem _ h)
    change (dwalkMap (gdetEdge R) (B.dwalk.append hbc rest.toDWalk)).1 α = 1
    rw [dwalkMap_append]
    change (dwalkMap (gdetEdge R) B.dwalk).1 α *
      (dwalkMap (gdetEdge R) rest.toDWalk).1 α = 1
    rw [ih hnotR, mul_one]
    cases B with
    | nilElt n =>
      change (gdetEdge R n.1).1 α = 1
      rw [gdetEdge_nil]
      rfl
    | intraSCC β w ha hb =>
      obtain ⟨_, _, hoth, _⟩ := intraGrpCoord_spec R w ha hb
      exact hoth α (fun h => hne (congrArg Subtype.val h))

theorem blockChain_gdet_fst_of_act (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} (bc : BlockChain z a b) {α : DNontrivSCC z}
    {κ₁ : GHComp (R α).P} {h : (R α).H} {κ₂ : GHComp (R α).P}
    (hmem : SigItem.act α κ₁ h κ₂ ∈ bc.sigmaForm R) :
    ¬ (h = 1 ∧ κ₁ = κ₂) ∧
      (dwalkMap (gdetEdge R) bc.toDWalk).1 α = uAlphaEnc κ₁ h κ₂ := by
  classical
  have hp := bc.sccList_pairwise
  induction bc with
  | single B =>
    cases B with
    | nilElt n => simp [BlockChain.sigmaForm, DBlock.sigList] at hmem
    | intraSCC β w ha hb =>
      simp only [BlockChain.sigmaForm, DBlock.sigList] at hmem
      split_ifs at hmem with htriv
      · simp at hmem
      · simp only [List.mem_singleton] at hmem
        have hβα : β = α := by
          apply Subtype.ext
          have := congrArg SigItem.scc hmem
          simpa [SigItem.scc] using this.symm
        subst hβα
        injection hmem with _ hκ1 hh hκ2
        subst hκ1
        subst hh
        subst hκ2
        obtain ⟨_, hgam, _, _⟩ := intraGrpCoord_spec R w ha hb
        exact ⟨htriv, hgam⟩
  | cons B hc hbc hdiff rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    change _ ∧
      (dwalkMap (gdetEdge R) (B.dwalk.append hbc rest.toDWalk)).1 α = _
    rw [dwalkMap_append]
    rcases List.mem_append.mp hmem with h1 | h2
    · have hα_eq : α.1 = B.scc := dblock_sigList_scc_subset R B h1
      have hnotR : α.1 ∉ rest.sccList := fun hr => (hhead α.1 hr).1 hα_eq.symm
      cases B with
      | nilElt n => simp [DBlock.sigList] at h1
      | intraSCC β w ha hb =>
        simp only [DBlock.sigList] at h1
        split_ifs at h1 with htriv
        · simp at h1
        · simp only [List.mem_singleton] at h1
          have hβα : β = α := by
            apply Subtype.ext
            simpa [SigItem.scc] using (congrArg SigItem.scc h1).symm
          subst hβα
          injection h1 with _ hκ1 hh hκ2
          subst hκ1
          subst hh
          subst hκ2
          obtain ⟨_, hgam, _, _⟩ := intraGrpCoord_spec R w ha hb
          refine ⟨htriv, ?_⟩
          change (dwalkMap (gdetEdge R) w).1 β *
            (dwalkMap (gdetEdge R) rest.toDWalk).1 β = _
          rw [hgam, blockChain_gdet_fst_of_not_mem R rest β hnotR, mul_one]
    · obtain ⟨hact, hgamR⟩ := ih h2 htail
      have hα_inR : α.1 ∈ rest.sccList := blockChain_sigmaForm_scc_mem R rest h2
      have hneB : α.1 ≠ B.scc := fun h => (hhead α.1 hα_inR).1 h.symm
      refine ⟨hact, ?_⟩
      change (dwalkMap (gdetEdge R) B.dwalk).1 α *
        (dwalkMap (gdetEdge R) rest.toDWalk).1 α = _
      rw [hgamR]
      have hB1 : (dwalkMap (gdetEdge R) B.dwalk).1 α = 1 := by
        cases B with
        | nilElt n =>
          change (gdetEdge R n.1).1 α = 1
          rw [gdetEdge_nil]
          rfl
        | intraSCC β w ha hb =>
          obtain ⟨_, _, hoth, _⟩ := intraGrpCoord_spec R w ha hb
          exact hoth α (fun h => hneB (congrArg Subtype.val h))
      rw [hB1, one_mul]

theorem blockChain_gdet_fst_of_no_act (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b : Q} (bc : BlockChain z a b) (α : DNontrivSCC z)
    (hno : ∀ κ₁ h κ₂, SigItem.act α κ₁ h κ₂ ∉ bc.sigmaForm R) :
    (dwalkMap (gdetEdge R) bc.toDWalk).1 α = 1 := by
  classical
  induction bc with
  | single B =>
    cases B with
    | nilElt n =>
      change (gdetEdge R n.1).1 α = 1
      rw [gdetEdge_nil]
      rfl
    | intraSCC β w ha hb =>
      by_cases hβα : β = α
      · subst hβα
        obtain ⟨_, hgam, _, _⟩ := intraGrpCoord_spec R w ha hb
        change (dwalkMap (gdetEdge R) w).1 β = 1
        rw [hgam]
        have htriv : intraGrpCoord R w ha hb = 1 ∧
            ghComp (R β).P (Sum.inl (reesCoord (R β) ha).1) =
              ghComp (R β).P (Sum.inr (reesCoord (R β) hb).2.2) := by
          by_contra hnt
          have hmem : SigItem.act β
              (ghComp (R β).P (Sum.inl (reesCoord (R β) ha).1))
              (intraGrpCoord R w ha hb)
              (ghComp (R β).P (Sum.inr (reesCoord (R β) hb).2.2)) ∈
              (BlockChain.single (DBlock.intraSCC β w ha hb)).sigmaForm R := by
            simp only [BlockChain.sigmaForm, DBlock.sigList]
            rw [ite_eq_right hnt]
            exact List.mem_singleton_self _
          exact hno _ _ _ hmem
        exact (uAlphaEnc_eq_one_iff _ _ _).mpr htriv
      · obtain ⟨_, _, hoth, _⟩ := intraGrpCoord_spec R w ha hb
        exact hoth α (Ne.symm hβα)
  | cons B hc hbc hdiff rest ih =>
    have hnoR : ∀ κ₁ h κ₂, SigItem.act α κ₁ h κ₂ ∉ rest.sigmaForm R :=
      fun κ₁ h κ₂ hm => hno κ₁ h κ₂ (List.mem_append_right _ hm)
    change (dwalkMap (gdetEdge R) (B.dwalk.append hbc rest.toDWalk)).1 α = 1
    rw [dwalkMap_append]
    change (dwalkMap (gdetEdge R) B.dwalk).1 α *
      (dwalkMap (gdetEdge R) rest.toDWalk).1 α = 1
    rw [ih hnoR, mul_one]
    cases B with
    | nilElt n =>
      change (gdetEdge R n.1).1 α = 1
      rw [gdetEdge_nil]
      rfl
    | intraSCC β w ha hb =>
      by_cases hβα : β = α
      · subst hβα
        obtain ⟨_, hgam, _, _⟩ := intraGrpCoord_spec R w ha hb
        rw [show (DBlock.intraSCC β w ha hb).dwalk = w from rfl, hgam]
        have htriv : intraGrpCoord R w ha hb = 1 ∧
            ghComp (R β).P (Sum.inl (reesCoord (R β) ha).1) =
              ghComp (R β).P (Sum.inr (reesCoord (R β) hb).2.2) := by
          by_contra hnt
          have hmem : SigItem.act β
              (ghComp (R β).P (Sum.inl (reesCoord (R β) ha).1))
              (intraGrpCoord R w ha hb)
              (ghComp (R β).P (Sum.inr (reesCoord (R β) hb).2.2)) ∈
              (DBlock.intraSCC β w ha hb).sigList R := by
            simp only [DBlock.sigList]
            rw [ite_eq_right hnt]
            exact List.mem_singleton_self _
          exact hno _ _ _ (List.mem_append_left _ hmem)
        exact (uAlphaEnc_eq_one_iff _ _ _).mpr htriv
      · obtain ⟨_, _, hoth, _⟩ := intraGrpCoord_spec R w ha hb
        exact hoth α (Ne.symm hβα)

/-- **Lemma 3.3 + Explicit Group Faithfulness**: Two walks have the same `σ`-normal form
iff their products in the explicit finite group `Gdet R = (∏_α U_α) × Unil` coincide. -/
theorem sigmaForm_eq_iff_gdet_eq (R : ∀ α : DNontrivSCC z, ReesRep z α)
    {a b c d : Q} (w1 : DWalk z a b) (w2 : DWalk z c d) :
    sigmaForm R w1 = sigmaForm R w2 ↔
      dwalkMap (gdetEdge R) w1 = dwalkMap (gdetEdge R) w2 := by
  let bc1 := toBlockChain w1
  let bc2 := toBlockChain w2
  have hw1 : bc1.toDWalk = w1 := toBlockChain_toDWalk w1
  have hw2 : bc2.toDWalk = w2 := toBlockChain_toDWalk w2
  change bc1.sigmaForm R = bc2.sigmaForm R ↔
    dwalkMap (gdetEdge R) w1 = dwalkMap (gdetEdge R) w2
  rw [← hw1, ← hw2]
  constructor
  · intro hsig
    apply Prod.ext
    · funext α
      by_cases hex : ∃ κ₁ h κ₂, SigItem.act α κ₁ h κ₂ ∈ bc1.sigmaForm R
      · rcases hex with ⟨κ₁, h, κ₂, hm1⟩
        have hm2 : SigItem.act α κ₁ h κ₂ ∈ bc2.sigmaForm R := hsig ▸ hm1
        rw [(blockChain_gdet_fst_of_act R bc1 hm1).2,
          (blockChain_gdet_fst_of_act R bc2 hm2).2]
      · push_neg at hex
        have hno2 : ∀ κ₁ h κ₂, SigItem.act α κ₁ h κ₂ ∉ bc2.sigmaForm R :=
          fun κ₁ h κ₂ => hsig ▸ hex κ₁ h κ₂
        rw [blockChain_gdet_fst_of_no_act R bc1 α hex,
          blockChain_gdet_fst_of_no_act R bc2 α hno2]
    · rw [blockChain_gdet_snd R bc1, blockChain_gdet_snd R bc2, hsig]
  · intro hgdet
    have hnil_eq : extractNil (bc1.sigmaForm R) = extractNil (bc2.sigmaForm R) := by
      have hsnd := congrArg Prod.snd hgdet
      rw [blockChain_gdet_snd R bc1, blockChain_gdet_snd R bc2] at hsnd
      exact unil_prod_injective (nodupFinset_closed (DNnil z))
        (mem_nodupFinset.mpr (blockChain_extractNil_nodup R bc1))
        (mem_nodupFinset.mpr (blockChain_extractNil_nodup R bc2)) hsnd
    have hmem : ∀ s : SigItem R, s ∈ bc1.sigmaForm R ↔ s ∈ bc2.sigmaForm R := by
      intro s
      cases s with
      | nil n =>
        rw [← mem_extractNil_iff, ← mem_extractNil_iff, hnil_eq]
      | act α κ₁ h κ₂ =>
        have hα := congrFun (congrArg Prod.fst hgdet) α
        constructor
        · intro hm1
          obtain ⟨hact1, hgam1⟩ := blockChain_gdet_fst_of_act R bc1 hm1
          by_cases hex2 : ∃ κ₁' h' κ₂', SigItem.act α κ₁' h' κ₂' ∈ bc2.sigmaForm R
          · rcases hex2 with ⟨κ₁', h', κ₂', hm2⟩
            obtain ⟨_, hgam2⟩ := blockChain_gdet_fst_of_act R bc2 hm2
            rw [hgam1, hgam2] at hα
            obtain ⟨rfl, rfl, rfl⟩ := uAlphaEnc_injective hact1 hα
            exact hm2
          · push_neg at hex2
            rw [hgam1, blockChain_gdet_fst_of_no_act R bc2 α hex2] at hα
            exact False.elim (hact1 ((uAlphaEnc_eq_one_iff _ _ _).mp hα))
        · intro hm2
          obtain ⟨hact2, hgam2⟩ := blockChain_gdet_fst_of_act R bc2 hm2
          by_cases hex1 : ∃ κ₁' h' κ₂', SigItem.act α κ₁' h' κ₂' ∈ bc1.sigmaForm R
          · rcases hex1 with ⟨κ₁', h', κ₂', hm1⟩
            obtain ⟨_, hgam1⟩ := blockChain_gdet_fst_of_act R bc1 hm1
            rw [hgam1, hgam2] at hα
            obtain ⟨rfl, rfl, rfl⟩ := uAlphaEnc_injective hact2 hα.symm
            exact hm1
          · push_neg at hex1
            rw [blockChain_gdet_fst_of_no_act R bc1 α hex1, hgam2] at hα
            exact False.elim (hact2 ((uAlphaEnc_eq_one_iff _ _ _).mp hα.symm))
    exact list_eq_of_mem_iff_of_asymm
      (fun s₁ s₂ h1 h2 => dsccStrict_asymm s₁.scc s₂.scc h1 h2)
      (blockChain_sigmaForm_pairwise R bc1) (blockChain_sigmaForm_pairwise R bc2) hmem

end NormalFormAndGdet

/-! ## Section 4. Theorem 3.5 Necessity of (C3) -/

section Theorem35Necessity

variable {I Λ G Q : Type} [Fintype I] [Fintype Λ] [Fintype G] [Group G]
  [Semigroup Q] [Fintype Q] [DecidableEq Q]

theorem dwalk_lift_allIdem {P : Λ → I → Bool}
    {T : Subsemigroup (Rees0 I G Λ P)} [Fintype T] {φ : T →ₙ* Q}
    (hsurj : Function.Surjective φ) {z : Q} (hz : IsZero z) (lift : Q → T)
    (hlift : ∀ q, φ (lift q) = q) {a b : Q} (w : DWalk z a b)
    (hidem : w.AllIdem) :
    ∃ (t : T) (i : I) (l : Λ), t.1.val = some (i, 1, l) ∧ φ t = w.prod := by
  classical
  let liftI : Q → T := fun q => if q * q = q then omegaPow (lift q) else lift q
  have hliftI : ∀ q, φ (liftI q) = q := by
    intro q
    unfold liftI
    split_ifs with hq
    · rw [map_omegaPow, hlift q, omegaPow_of_idem hq]
    · exact hlift q
  have hliftI_one : ∀ q, q ≠ z → q * q = q →
      ∃ i l, (liftI q).1.val = some (i, 1, l) := by
    intro q hq hqi
    have hval_ne : (liftI q).1.val ≠ none := by
      intro hnone
      exact hq (by rw [← hliftI q]; exact rees_none_maps_to_zero hsurj hz hnone)
    have hid_t : liftI q * liftI q = liftI q := by
      unfold liftI
      rw [ite_eq_left hqi]
      exact omegaPow_idem _
    cases hv : (liftI q).1.val with
    | none => exact absurd hv hval_ne
    | some p =>
      rcases p with ⟨i, g, l⟩
      have h := congrArg (fun x : T => x.1.val) hid_t
      change (reesMul (liftI q).1 (liftI q).1).val = (liftI q).1.val at h
      rw [reesMul, hv] at h
      cases hP : P l i
      · simp [hP] at h
      · simp only [hP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨i, l, by rw [group_idem_eq_one h.2.1]⟩
  suffices ∀ {u v : Q} (w' : DWalk z u v), w'.AllIdem →
      ∃ (t : T) (i : I) (l : Λ) (l_u : Λ),
        (liftI u).1.val = some (i, 1, l_u) ∧
        t.1.val = some (i, 1, l) ∧ φ t = w'.prod by
    obtain ⟨t, i, l, _, _, ht, hphi⟩ := this w hidem
    exact ⟨t, i, l, ht, hphi⟩
  intro u v w'
  induction w' with
  | single x hx =>
    intro hxi
    obtain ⟨i, l, hv⟩ := hliftI_one x hx hxi
    exact ⟨liftI x, i, l, l, hv, hv, hliftI x⟩
  | cons hx hxy rest ih =>
    rename_i x y d
    intro ⟨hxi, hrest⟩
    obtain ⟨t_r, iy, ld, ly, hy_val, tr_val, hphi_r⟩ := ih hrest
    obtain ⟨ix, lx, hx_val⟩ := hliftI_one x hx hxi
    have hmul_ne : (liftI x * liftI y).1.val ≠ none := by
      intro hnone
      have := rees_none_maps_to_zero hsurj hz hnone
      rw [map_mul, hliftI x, hliftI y] at this
      exact hxy this
    have hP : P lx iy = true := by
      change (reesMul (liftI x).1 (liftI y).1).val ≠ none at hmul_ne
      rw [reesMul, hx_val, hy_val] at hmul_ne
      cases hp : P lx iy
      · simp [hp] at hmul_ne
      · rfl
    refine ⟨liftI x * t_r, ix, ld, lx, hx_val, ?_, ?_⟩
    · change (reesMul (liftI x).1 t_r.1).val = some (ix, 1, ld)
      rw [reesMul, hx_val, tr_val]
      simp [hP]
    · rw [map_mul, hliftI x, hphi_r]
      rfl

theorem rees_pair_P_true {P : Λ → I → Bool}
    {T : Subsemigroup (Rees0 I G Λ P)} {φ : T →ₙ* Q}
    (hsurj : Function.Surjective φ) {z : Q} (hz : IsZero z) {u v : T}
    {iu iv : I} {gu gv : G} {lu lv : Λ}
    (hu : u.1.val = some (iu, gu, lu)) (hv : v.1.val = some (iv, gv, lv))
    (hne : φ u * φ v ≠ z) : P lu iv = true := by
  have hmul_ne : (u * v).1.val ≠ none := by
    intro hnone
    have := rees_none_maps_to_zero hsurj hz hnone
    rw [map_mul] at this
    exact hne this
  change (reesMul u.1 v.1).val ≠ none at hmul_ne
  rw [reesMul, hu, hv] at hmul_ne
  cases hp : P lu iv
  · simp [hp] at hmul_ne
  · rfl

theorem block_left_mul_ne {z a b : Q} (hz : IsZero z)
    (R : ∀ α : DNontrivSCC z, ReesRep z α) (B : DBlock z a b) {q : Q}
    (hq : q * a ≠ z) : q * B.prod ≠ z := by
  cases B with
  | nilElt _ => exact hq
  | intraSCC α w ha hb =>
    let hW := intraGrpCoord R w ha hb
    obtain ⟨hprod, _, _, _⟩ := intraGrpCoord_spec R w ha hb
    obtain ⟨v, hv⟩ := reesRep_right_factor (R α)
      (i := (reesCoord (R α) ha).1) (h₁ := hW)
      (h₂ := (reesCoord (R α) ha).2.1)
      (l₁ := (reesCoord (R α) hb).2.2)
      (l₂ := (reesCoord (R α) ha).2.2)
    rw [← hprod, reesCoord_spec (R α) ha] at hv
    have hv' : w.prod * v = a := by simpa using hv
    intro h0
    have h0' : q * w.prod = z := by
      simpa [DBlock.prod, DBlock.dwalk] using h0
    have : q * a = z := by
      rw [← hv', ← mul_assoc, h0', (hz v).1]
    exact hq this

theorem block_right_mul_ne {z a b : Q} (hz : IsZero z)
    (R : ∀ α : DNontrivSCC z, ReesRep z α) (B : DBlock z a b) {q : Q}
    (hq : b * q ≠ z) : B.prod * q ≠ z := by
  cases B with
  | nilElt _ => exact hq
  | intraSCC α w ha hb =>
    let hW := intraGrpCoord R w ha hb
    obtain ⟨hprod, _, _, _⟩ := intraGrpCoord_spec R w ha hb
    obtain ⟨u, hu⟩ := reesRep_left_factor (R α)
      (i₁ := (reesCoord (R α) ha).1) (i₂ := (reesCoord (R α) hb).1)
      (h₁ := hW) (h₂ := (reesCoord (R α) hb).2.1)
      (l := (reesCoord (R α) hb).2.2)
    rw [← hprod, reesCoord_spec (R α) hb] at hu
    have hu' : u * w.prod = b := by simpa using hu
    intro h0
    have h0' : w.prod * q = z := by
      simpa [DBlock.prod, DBlock.dwalk] using h0
    have : b * q = z := by
      rw [← hu', mul_assoc, h0', (hz u).2]
    exact hq this

/-- **Theorem 3.5 Necessity of (C3)**. -/
theorem theorem_3_5_c3_necessity {z : Q} (hz : IsZero z) (hdiv : InDRclass Q)
    (R : ∀ α : DNontrivSCC z, ReesRep z α) {a b : Q} (w1 w2 : DWalk z a b)
    (hsig : sigmaForm R w1 = sigmaForm R w2) : w1.prod = w2.prod := by
  classical
  have hc1 : C1ClosedRegular z := theorem_3_5_c1_necessity hz hdiv
  rcases hdiv with ⟨I, Λ, G, _, _, _, _, _, _, P, _, T, φ, hsurj⟩
  let lift : Q → T := fun q => Classical.choose (hsurj q)
  have hlift : ∀ q, φ (lift q) = q := fun q => Classical.choose_spec (hsurj q)
  have lift_some : ∀ q : Q, q ≠ z → ∃ i g l, (lift q).1.val = some (i, g, l) := by
    intro q hq
    cases hv : (lift q).1.val with
    | none =>
      exact absurd (by rw [← hlift q]; exact rees_none_maps_to_zero hsurj hz hv) hq
    | some p => exact ⟨p.1, p.2.1, p.2.2, rfl⟩
  let gCoord : Q → G := fun q =>
    match (lift q).1.val with
    | none => 1
    | some p => p.2.1
  let iCoord : Q → I := fun q =>
    if h : ∃ i g l, (lift q).1.val = some (i, g, l) then
      Classical.choose h
    else
      Classical.arbitrary I
  let lCoord : Q → Λ := fun q =>
    if h : ∃ i g l, (lift q).1.val = some (i, g, l) then
      Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    else
      Classical.arbitrary Λ
  have lift_coords : ∀ q : Q, q ≠ z →
      (lift q).1.val = some (iCoord q, gCoord q, lCoord q) := by
    intro q hq
    have hex := lift_some q hq
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    have hi : iCoord q = Classical.choose hex := by
      unfold iCoord
      rw [dite_eq_left hex]
    have hl : lCoord q = Classical.choose (Classical.choose_spec (Classical.choose_spec hex)) := by
      unfold lCoord
      rw [dite_eq_left hex]
    have hg : gCoord q = Classical.choose (Classical.choose_spec hex) := by
      have hcong := congrArg
        (fun o : Option (I × G × Λ) =>
          match o with
          | none => (1 : G)
          | some p => p.2.1) hsp
      unfold gCoord
      simpa using hcong
    rw [hi, hg, hl]
    exact hsp
  let sigG : SigItem R → G
    | .nil n => gCoord n.1.1
    | .act α κ₁ h κ₂ =>
      gCoord ((R α).toQ ⟨some (repCompI (R α) κ₁, h, repCompL (R α) κ₂)⟩)
  -- Step 1: Canonical lift for a single block `B : DBlock z u v`
  have block_lift : ∀ {u v : Q} (B : DBlock z u v),
      ∃ (t : T) (iL : I) (lR : Λ), t.1.val = some (iL, ((B.sigList R).map sigG).prod, lR) ∧
        φ t = B.prod ∧
        (¬ DReach1 z ⟨u, B.fst_ne⟩ ⟨u, B.fst_ne⟩ → iL = iCoord u) ∧
        (¬ DReach1 z ⟨v, B.snd_ne⟩ ⟨v, B.snd_ne⟩ → lR = lCoord v) := by
    intro u v B
    cases B with
    | nilElt n =>
      refine ⟨lift n.1.1, iCoord n.1.1, lCoord n.1.1, ?_, hlift n.1.1,
        fun _ => rfl, fun _ => rfl⟩
      simpa [DBlock.sigList, sigG] using lift_coords n.1.1 n.1.2
    | intraSCC α wB haB hbB =>
      let hW := intraGrpCoord R wB haB hbB
      obtain ⟨hprodW, _, _, _⟩ := intraGrpCoord_spec R wB haB hbB
      let i1 := (reesCoord (R α) haB).1
      let l2 := (reesCoord (R α) hbB).2.2
      let κ₁ := ghComp (R α).P (Sum.inl i1)
      let κ₂ := ghComp (R α).P (Sum.inr l2)
      have hru : DReach1 z ⟨u, wB.fst_ne⟩ ⟨u, wB.fst_ne⟩ := inJ_reach1 haB haB
      have hrv : DReach1 z ⟨v, wB.snd_ne⟩ ⟨v, wB.snd_ne⟩ := inJ_reach1 hbB hbB
      by_cases htriv : hW = 1 ∧ κ₁ = κ₂
      · -- Inactive block: lift via Lemma 3.4 idempotent DWalk
        have hsig_nil : (DBlock.intraSCC α wB haB hbB).sigList R = [] := by
          simp only [DBlock.sigList]
          rw [ite_eq_left htriv]
        obtain ⟨_, _, wI, _, _, hwI_idem, hwI_prod⟩ := lemma_3_4_inactive (R α) htriv.2
        obtain ⟨tI, iI, lI, htI, hphiI⟩ :=
          dwalk_lift_allIdem hsurj hz lift hlift wI hwI_idem
        refine ⟨tI, iI, lI, ?_, ?_, fun h => absurd hru h, fun h => absurd hrv h⟩
        · rw [hsig_nil]
          exact htI
        · rw [hphiI, hwI_prod, ← htriv.1, ← hprodW]
          rfl
      · -- Active block: squeeze into canonical representative `(repCompI κ₁, hW, repCompL κ₂)`
        have hsig_act : (DBlock.intraSCC α wB haB hbB).sigList R = [.act α κ₁ hW κ₂] := by
          simp only [DBlock.sigList]
          rw [ite_eq_right (fun h => absurd h htriv)]
        let iR0 := repCompI (R α) κ₁
        let lR0 := repCompL (R α) κ₂
        let qCan := (R α).toQ ⟨some (iR0, hW, lR0)⟩
        have hqCan_ne : qCan ≠ z := (R α).toQ_ne iR0 hW lR0
        have hκL : ghComp (R α).P (Sum.inl i1) = ghComp (R α).P (Sum.inl iR0) :=
          (repCompI_spec (R α) κ₁).symm
        have hκR : ghComp (R α).P (Sum.inr l2) = ghComp (R α).P (Sum.inr lR0) :=
          (repCompL_spec (R α) κ₂).symm
        obtain ⟨_, _, _, wL, _, hwL_idem, _, hwL_mul⟩ := lemma_3_4_left (R α) hW lR0 hκL
        obtain ⟨_, _, _, wR, _, hwR_idem, _, hwR_mul⟩ := lemma_3_4_right (R α) i1 hW hκR
        obtain ⟨tL, iL, lL, htL, hphiL⟩ :=
          dwalk_lift_allIdem hsurj hz lift hlift wL hwL_idem
        obtain ⟨tR, iR, lR, htR, hphiR⟩ :=
          dwalk_lift_allIdem hsurj hz lift hlift wR hwR_idem
        have htCan := lift_coords qCan hqCan_ne
        have hP1 : P lL (iCoord qCan) = true := rees_pair_P_true hsurj hz htL htCan (by
          rw [hphiL, hlift qCan, hwL_mul]
          exact (R α).toQ_ne i1 hW lR0)
        have hLC : (tL * lift qCan).1.val = some (iL, gCoord qCan, lCoord qCan) := by
          change (reesMul tL.1 (lift qCan).1).val = _
          rw [reesMul, htL, htCan]
          simp [hP1]
        have hphiLC : φ (tL * lift qCan) = (R α).toQ ⟨some (i1, hW, lR0)⟩ := by
          rw [map_mul, hphiL, hlift qCan, hwL_mul]
        have hP2 : P (lCoord qCan) iR = true := rees_pair_P_true hsurj hz hLC htR (by
          rw [hphiLC, hphiR, hwR_mul]
          exact (R α).toQ_ne i1 hW l2)
        have hLCR : ((tL * lift qCan) * tR).1.val = some (iL, gCoord qCan, lR) := by
          change (reesMul (tL * lift qCan).1 tR.1).val = _
          rw [reesMul, hLC, htR]
          simp [hP2]
        refine ⟨(tL * lift qCan) * tR, iL, lR, ?_, ?_, fun h => absurd hru h,
          fun h => absurd hrv h⟩
        · rw [hsig_act]
          simpa [sigG, qCan, iR0, lR0] using hLCR
        · rw [map_mul, hphiLC, hphiR, hwR_mul, ← hprodW]
          rfl
  -- Step 2: Lift any `BlockChain z u v` preserving `σ`-product and endpoint linkability
  have chain_lift : ∀ {u v : Q} (bc : BlockChain z u v),
      ∃ (t : T) (iL : I) (lR : Λ),
        t.1.val = some (iL, ((bc.sigmaForm R).map sigG).prod, lR) ∧ φ t = bc.prod ∧
        (∀ (x : T) (ix : I) (gx : G) (lx : Λ), x.1.val = some (ix, gx, lx) →
          φ x * u ≠ z → P lx iL = true) ∧
        (∀ (y : T) (iy : I) (gy : G) (ly : Λ), y.1.val = some (iy, gy, ly) →
          v * φ y ≠ z → P lR iy = true) ∧
        (¬ DReach1 z ⟨u, bc.fst_ne⟩ ⟨u, bc.fst_ne⟩ → iL = iCoord u) ∧
        (¬ DReach1 z ⟨v, bc.snd_ne⟩ ⟨v, bc.snd_ne⟩ → lR = lCoord v) := by
    intro u v bc
    induction bc with
    | single B =>
      obtain ⟨t, iL, lR, ht, hphi, hnilL, hnilR⟩ := block_lift B
      refine ⟨t, iL, lR, ht, hphi, ?_, ?_, hnilL, hnilR⟩
      · intro x ix gx lx hx hxu
        exact rees_pair_P_true hsurj hz hx ht (by
          rw [hphi]
          exact block_left_mul_ne hz R B hxu)
      · intro y iy gy ly hy hvy
        exact rees_pair_P_true hsurj hz ht hy (by
          rw [hphi]
          exact block_right_mul_ne hz R B hvy)
    | cons B hc hbc hdiff rest ih =>
      obtain ⟨tB, iB, lB, htB, hphiB, hnilL, _⟩ := block_lift B
      obtain ⟨tR, iR, lR, htR, hphiR, hleftR, hrightR, _, hnilR⟩ := ih
      have hPB : P lB iR = true := hleftR tB iB _ lB htB (by
        rw [hphiB]
        exact block_right_mul_ne hz R B hbc)
      have hmul_val : (tB * tR).1.val =
          some (iB, (((BlockChain.cons B hc hbc hdiff rest).sigmaForm R).map sigG).prod, lR) := by
        change (reesMul tB.1 tR.1).val = _
        rw [reesMul, htB, htR]
        simp [hPB, BlockChain.sigmaForm, List.map_append, List.prod_append]
      refine ⟨tB * tR, iB, lR, hmul_val, ?_, ?_, hrightR, hnilL, hnilR⟩
      · rw [map_mul, hphiB, hphiR, BlockChain.prod_cons]
      · intro x ix gx lx hx hxu
        exact rees_pair_P_true hsurj hz hx htB (by
          rw [hphiB]
          exact block_left_mul_ne hz R B hxu)
  -- Step 3: Left and right anchors for `a` and `b`, unifying endpoints to `(iCoord a, g, lCoord b)`
  have anchored_lift : ∀ (w : DWalk z a b),
      ∃ t : T, t.1.val = some (iCoord a, ((sigmaForm R w).map sigG).prod, lCoord b) ∧
        φ t = w.prod := by
    intro w
    let bc := toBlockChain w
    obtain ⟨t0, i0, l0, ht0, hphi0, hleft0, hright0, hnilL, hnilR⟩ := chain_lift bc
    -- Anchor on the left
    have hL : ∃ tL : T,
        tL.1.val = some (iCoord a, ((bc.sigmaForm R).map sigG).prod, l0) ∧ φ tL = w.prod := by
      by_cases hra : DReach1 z ⟨a, w.fst_ne⟩ ⟨a, w.fst_ne⟩
      · let αa : DNontrivSCC z :=
          ⟨dSCCMk z ⟨a, w.fst_ne⟩, ⟨⟨a, w.fst_ne⟩, rfl, hra⟩⟩
        obtain ⟨u, hau, ⟨wu⟩⟩ := inJ_reach1 (α := αa) rfl rfl
        have hcl : ∃ (c : Q) (hca : c * a ≠ z) (wc : DWalk z a c), True := by
          rcases wu.splitLast with ⟨hu, _⟩ | ⟨c, hca, w', _⟩
          · exact ⟨a, by simpa [hu] using hau, .single a w.fst_ne, trivial⟩
          · exact ⟨c, hca, .cons w.fst_ne hau w', trivial⟩
        obtain ⟨c, hca, wc, _⟩ := hcl
        obtain ⟨_, _, hea, _⟩ := hc1 wc hca
        obtain ⟨twc, ia, gwc, lc, _, _, _, _, ha_val, hc_val, htwc, hphi_wc⟩ :=
          dwalk_lift hsurj hz lift hlift wc
        have hia : ia = iCoord a := by
          have h := ha_val.symm.trans (lift_coords a w.fst_ne)
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact h.1
        have hPca : P lc ia = true := rees_pair_P_true hsurj hz hc_val ha_val (by
          rw [hlift c, hlift a]
          exact hca)
        have heL_val : (omegaPow twc).1.val = some (iCoord a, 1, lc) := by
          rw [← hia]
          exact rees_omegaPow_diag htwc hPca
        have hphi_eL : φ (omegaPow twc) * a = a := by
          rw [map_omegaPow, hphi_wc]
          exact hea
        have hP_link : P lc i0 = true := hleft0 (omegaPow twc) (iCoord a) 1 lc heL_val (by
          rw [hphi_eL]
          exact w.fst_ne)
        refine ⟨omegaPow twc * t0, ?_, ?_⟩
        · change (reesMul (omegaPow twc).1 t0.1).val = _
          rw [reesMul, heL_val, ht0]
          simp [hP_link]
        · rw [map_mul, hphi0, toBlockChain_prod]
          rcases w.prod_starts_left with h1 | ⟨v, h1⟩
          · rw [h1, hphi_eL]
          · rw [h1, ← mul_assoc, hphi_eL]
      · refine ⟨t0, ?_, hphi0.trans (toBlockChain_prod w)⟩
        rw [hnilL hra] at ht0
        exact ht0
    obtain ⟨tL, htL, hphiL⟩ := hL
    -- Anchor on the right
    by_cases hrb : DReach1 z ⟨b, w.snd_ne⟩ ⟨b, w.snd_ne⟩
    · let αb : DNontrivSCC z :=
        ⟨dSCCMk z ⟨b, w.snd_ne⟩, ⟨⟨b, w.snd_ne⟩, rfl, hrb⟩⟩
      obtain ⟨u, hbu, ⟨wu⟩⟩ := inJ_reach1 (α := αb) rfl rfl
      obtain ⟨_, _, _, hbe⟩ := hc1 wu hbu
      obtain ⟨twu, iu, gwu, lb, _, _, _, _, hu_val, hb_val, htwu, hphi_wu⟩ :=
        dwalk_lift hsurj hz lift hlift wu
      have hlb : lb = lCoord b := by
        have h := hb_val.symm.trans (lift_coords b w.snd_ne)
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact h.2.2
      have hPbu : P lb iu = true := rees_pair_P_true hsurj hz hb_val hu_val (by
        rw [hlift b, hlift u.1]
        exact hbu)
      have heR_val : (omegaPow twu).1.val = some (iu, 1, lCoord b) := by
        rw [← hlb]
        exact rees_omegaPow_diag htwu hPbu
      have hphi_eR : b * φ (omegaPow twu) = b := by
        rw [map_omegaPow, hphi_wu]
        exact hbe
      have hP_link : P l0 iu = true := hright0 (omegaPow twu) iu 1 (lCoord b) heR_val (by
        rw [hphi_eR]
        exact w.snd_ne)
      refine ⟨tL * omegaPow twu, ?_, ?_⟩
      · change (reesMul tL.1 (omegaPow twu).1).val = _
        rw [reesMul, htL, heR_val]
        simp [hP_link, bc, sigmaForm]
      · rw [map_mul, hphiL]
        rcases w.prod_ends_right with h1 | ⟨u', h1⟩
        · rw [h1, hphi_eR]
        · rw [h1, mul_assoc, hphi_eR]
    · refine ⟨tL, ?_, hphiL⟩
      rw [hnilR hrb] at htL
      exact htL
  obtain ⟨t1, ht1, hphi1⟩ := anchored_lift w1
  obtain ⟨t2, ht2, hphi2⟩ := anchored_lift w2
  have ht : t1 = t2 := by
    apply Subtype.ext; ext
    rw [ht1, ht2, hsig]
  rw [← hphi1, ← hphi2, ht]

end Theorem35Necessity

/-! ## Section 5. Theorem 3.5 Sufficiency and Full Iff -/

section Theorem35Main

variable {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q]

theorem theorem_3_5_sufficiency {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (hc2 : C2Aperiodic (Q := Q))
    (hc3 : ∀ (R : ∀ α : DNontrivSCC z, ReesRep z α), ∀ {a b : Q} (w1 w2 : DWalk z a b),
      sigmaForm R w1 = sigmaForm R w2 → w1.prod = w2.prod) : InDRclass Q := by
  classical
  let R : ∀ α : DNontrivSCC z, ReesRep z α := fun α => Classical.choice (lemma_3_2 hz hc1 hc2 α)
  letI : Group (Unil (nodupFinset (DNnil z))) := unilGroup (nodupFinset_closed (DNnil z))
  letI : Fintype (DSCC z) := Quotient.fintype (dSCCSetoid z)
  letI : ∀ α : DNontrivSCC z, Fintype (GHComp (R α).P) := fun α =>
    Quotient.fintype (ghSetoid (R α).P)
  have hprod_eq : ∀ {a b a' b' : Q} (ha : a' = a) (hb : b' = b) (w' : DWalk z a' b')
      (w : DWalk z a b), dwalkMap (gdetEdge R) w' = dwalkMap (gdetEdge R) w → w'.prod = w.prod := by
    intro a b a' b' ha hb w' w hgam
    subst ha
    subst hb
    exact hc3 R w' w ((sigmaForm_eq_iff_gdet_eq R w' w).mpr hgam)
  let T : Subsemigroup (Rees0 (Option (Qnz z)) (Gdet R) (Option (Qnz z)) (reesHostP z)) :=
    { carrier := { s |
        s.val = none ∨
          ∃ (a b : Qnz z) (g : Gdet R), s.val = some (some a, g, some b) ∧
            ∃ w : DWalk z a.1 b.1, dwalkMap (gdetEdge R) w = g }
      mul_mem' := by
        rintro s1 s2 (h1 | ⟨a, b, g1, h1, w1, hg1⟩) (h2 | ⟨c, d, g2, h2, w2, hg2⟩)
        · left
          change (reesMul s1 s2).val = none
          simp [reesMul, h1]
        · left
          change (reesMul s1 s2).val = none
          simp [reesMul, h1]
        · left
          change (reesMul s1 s2).val = none
          simp [reesMul, h1, h2]
        · by_cases hbc : b.1 * c.1 ≠ z
          · right
            refine ⟨a, d, g1 * g2, ?_, w1.append hbc w2, ?_⟩
            · change (reesMul s1 s2).val = some (some a, g1 * g2, some d)
              simp [reesMul, h1, h2, reesHostP, hbc]
            · rw [dwalkMap_append, hg1, hg2]
          · left
            change (reesMul s1 s2).val = none
            simp [reesMul, h1, h2, reesHostP, hbc] }
  let phi : T → Q := fun t =>
    if h : ∃ (a b : Qnz z) (g : Gdet R), t.1.val = some (some a, g, some b) ∧
        ∃ w : DWalk z a.1 b.1, dwalkMap (gdetEdge R) w = g then
      (Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec h))).2).prod
    else z
  have phi_eq : ∀ {t : T} {a b : Qnz z} {g : Gdet R}
      (ht : t.1.val = some (some a, g, some b)) (w : DWalk z a.1 b.1)
      (hg : dwalkMap (gdetEdge R) w = g), phi t = w.prod := by
    intro t a b g ht w hg
    have hex : ∃ (a' b' : Qnz z) (g' : Gdet R),
        t.1.val = some (some a', g', some b') ∧
          ∃ w' : DWalk z a'.1 b'.1, dwalkMap (gdetEdge R) w' = g' :=
      ⟨a, b, g, ht, w, hg⟩
    change (if h : _ then _ else z) = w.prod
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    have hEq := hspec.1.symm.trans ht
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    exact hprod_eq (congrArg Subtype.val hEq.1) (congrArg Subtype.val hEq.2.2) _ w
      ((Classical.choose_spec hspec.2).trans (hEq.2.1.trans hg.symm))
  have phi_none : ∀ {t : T}, t.1.val = none → phi t = z := by
    intro t ht
    change (if h : _ then _ else z) = z
    have hneg : ¬ ∃ (a b : Qnz z) (g : Gdet R), t.1.val = some (some a, g, some b) ∧
        ∃ w : DWalk z a.1 b.1, dwalkMap (gdetEdge R) w = g := by
      rintro ⟨a, b, g, h, _⟩
      rw [ht] at h
      simp at h
    simp only [hneg, ↓reduceDIte]
  refine ⟨Option (Qnz z), Option (Qnz z), Gdet R, inferInstance, inferInstance, inferInstance,
    ⟨none⟩, ⟨none⟩, inferInstance, reesHostP z, reesHostP_regular z, T, ⟨phi, ?_⟩, ?_⟩
  · intro t1 t2
    rcases t1.2 with h1 | ⟨a, b, g1, h1, w1, hg1⟩
    · have h12 : (t1 * t2).1.val = none := by
        change (reesMul t1.1 t2.1).val = none
        simp [reesMul, h1]
      rw [phi_none h12, phi_none h1, (hz _).1]
    · rcases t2.2 with h2 | ⟨c, d, g2, h2, w2, hg2⟩
      · have h12 : (t1 * t2).1.val = none := by
          change (reesMul t1.1 t2.1).val = none
          simp [reesMul, h1, h2]
        rw [phi_none h12, phi_none h2, (hz _).2]
      · rw [phi_eq h1 w1 hg1, phi_eq h2 w2 hg2]
        by_cases hbc : b.1 * c.1 ≠ z
        · have h12 : (t1 * t2).1.val = some (some a, g1 * g2, some d) := by
            change (reesMul t1.1 t2.1).val = some (some a, g1 * g2, some d)
            simp [reesMul, h1, h2, reesHostP, hbc]
          rw [phi_eq h12 (w1.append hbc w2) (by rw [dwalkMap_append, hg1, hg2]),
            DWalk.prod_append]
        · push_neg at hbc
          have h12 : (t1 * t2).1.val = none := by
            change (reesMul t1.1 t2.1).val = none
            simp [reesMul, h1, h2, reesHostP, hbc]
          rw [phi_none h12, DWalk.prod_mul_eq_zero hz w1 w2 hbc]
  · intro q
    by_cases hq : q = z
    · refine ⟨⟨⟨none⟩, Or.inl rfl⟩, ?_⟩
      rw [hq]
      exact phi_none rfl
    · let x : Qnz z := ⟨q, hq⟩
      let t : T := ⟨⟨some (some x, gdetEdge R x, some x)⟩, Or.inr
        ⟨x, x, gdetEdge R x, rfl, .single q hq, rfl⟩⟩
      refine ⟨t, ?_⟩
      change phi t = q
      exact phi_eq (t := t) (a := x) (b := x) (g := gdetEdge R x)
        rfl (.single q hq) rfl

/-- **Theorem 3.5 (Full Iff)**: General finite 0-1 Rees matrix semigroup divisors with zero. -/
theorem theorem_3_5 {z : Q} (hz : IsZero z) : InDRclass Q ↔
    C1ClosedRegular z ∧ C2Aperiodic (Q := Q) ∧
      (∀ (R : ∀ α : DNontrivSCC z, ReesRep z α), ∀ {a b : Q} (w1 w2 : DWalk z a b),
        sigmaForm R w1 = sigmaForm R w2 → w1.prod = w2.prod) :=
  ⟨fun hdiv => ⟨theorem_3_5_c1_necessity hz hdiv, theorem_3_5_c2_necessity hdiv,
      fun R _ _ w1 w2 hsig => theorem_3_5_c3_necessity hz hdiv R w1 w2 hsig⟩,
    fun ⟨hc1, hc2, hc3⟩ => theorem_3_5_sufficiency hz hc1 hc2 hc3⟩

end Theorem35Main

end DivisorCore
