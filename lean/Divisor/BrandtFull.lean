import Mathlib.Divisor.CoreTheorems
import Mathlib.Divisor.ExplicitGroups

namespace DivisorCore

/-!
# Theorem 2.3 (Full Iff): General Finite Brandt Semigroup Divisors

Proves `theorem_2_3 : InDBclass Q ↔ DCR z` by constructing the explicit finite host
`B_I((∏_α H_α) × Unil)` using Lemma 5.2 and SCC basepoint trivialization.
-/

/-! ## Section 1. SCC Decomposition of `Γ_Q` -/

section GraphSCC

variable {Q : Type} [Mul Q]

def Reach (z : Q) (u v : GammaVertex z) : Prop :=
  Nonempty (GWalk z u v)

def SameSCC (z : Q) (u v : GammaVertex z) : Prop :=
  u = v ∨ (Reach z u v ∧ Reach z v u)

def sccSetoid (z : Q) : Setoid (GammaVertex z) where
  r := SameSCC z
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩),
     fun h1 h2 => by
       rcases h1 with rfl | ⟨⟨w12⟩, ⟨w21⟩⟩
       · exact h2
       · rcases h2 with rfl | ⟨⟨w23⟩, ⟨w32⟩⟩
         · exact Or.inr ⟨⟨w12⟩, ⟨w21⟩⟩
         · exact Or.inr ⟨⟨w12.append rfl w23⟩, ⟨w32.append rfl w21⟩⟩⟩

def SCC (z : Q) : Type := Quotient (sccSetoid z)

def sccMk (z : Q) (u : GammaVertex z) : SCC z :=
  Quotient.mk (sccSetoid z) u

theorem sccMk_eq_iff {z : Q} {u v : GammaVertex z} :
    sccMk z u = sccMk z v ↔ SameSCC z u v :=
  Quotient.eq

theorem reach_of_sameSCC_and_loop {z : Q} {u v : GammaVertex z}
    (hs : SameSCC z u v) (hu : Reach z u u) :
    Reach z u v ∧ Reach z v u := by
  rcases hs with rfl | h
  · exact ⟨hu, hu⟩
  · exact h

theorem loop_of_sameSCC_edge {z : Q} {x : Qnz z} (hs : SameSCC z (ell z x) (rr z x)) :
    Reach z (ell z x) (ell z x) := by
  rcases hs with h | ⟨_, ⟨w⟩⟩
  · exact ⟨h ▸ GWalk.single x⟩
  · exact ⟨GWalk.cons x rfl w⟩

theorem loop_right_of_sameSCC_walk {z : Q} {u v : GammaVertex z}
    (hs : SameSCC z u v) (w : GWalk z u v) : Reach z v v := by
  rcases hs with rfl | ⟨_, ⟨wb⟩⟩
  · exact ⟨w⟩
  · exact ⟨wb.append rfl w⟩

abbrev NontrivSCC (z : Q) := { α : SCC z // ∃ i : GammaVertex z, sccMk z i = α ∧ Reach z i i }

noncomputable def sccBase {z : Q} (α : NontrivSCC z) : GammaVertex z :=
  Classical.choose α.2

theorem sccBase_mk {z : Q} (α : NontrivSCC z) : sccMk z (sccBase α) = α.1 :=
  (Classical.choose_spec α.2).1

theorem sccBase_reach {z : Q} (α : NontrivSCC z) : Reach z (sccBase α) (sccBase α) :=
  (Classical.choose_spec α.2).2

abbrev Nnil (z : Q) := { x : Qnz z // ¬ SameSCC z (ell z x) (rr z x) }

noncomputable def GWalk.nilSeq {z : Q} {u v : GammaVertex z} : GWalk z u v → List (Nnil z)
  | .single x =>
    open Classical in
    if h : ¬ SameSCC z (ell z x) (rr z x) then [⟨x, h⟩] else []
  | .cons x _ rest =>
    open Classical in
    (if h : ¬ SameSCC z (ell z x) (rr z x) then [⟨x, h⟩] else []) ++ rest.nilSeq

theorem nilSeq_single_pos {z : Q} {x : Qnz z} (h : ¬ SameSCC z (ell z x) (rr z x)) :
    (GWalk.single x).nilSeq = [⟨x, h⟩] := by
  unfold GWalk.nilSeq; simp [h]

theorem nilSeq_single_neg {z : Q} {x : Qnz z} (h : SameSCC z (ell z x) (rr z x)) :
    (GWalk.single x).nilSeq = [] := by
  unfold GWalk.nilSeq; simp [h]

theorem nilSeq_cons_pos {z : Q} {u v : GammaVertex z} (x : Qnz z) (heq : rr z x = u)
    (rest : GWalk z u v) (h : ¬ SameSCC z (ell z x) (rr z x)) :
    (GWalk.cons x heq rest).nilSeq = ⟨x, h⟩ :: rest.nilSeq := by
  rw [GWalk.nilSeq]
  simp [h]

theorem nilSeq_cons_neg {z : Q} {u v : GammaVertex z} (x : Qnz z) (heq : rr z x = u)
    (rest : GWalk z u v) (h : SameSCC z (ell z x) (rr z x)) :
    (GWalk.cons x heq rest).nilSeq = rest.nilSeq := by
  rw [GWalk.nilSeq]
  simp [h]

theorem GWalk.reach_of_mem_nilSeq {z : Q} {u v : GammaVertex z}
    (w : GWalk z u v) {n : Nnil z} (hn : n ∈ w.nilSeq) :
    (u = ell z n.1 ∨ Reach z u (ell z n.1)) ∧ (rr z n.1 = v ∨ Reach z (rr z n.1) v) := by
  induction w with
  | single x =>
    by_cases hx : SameSCC z (ell z x) (rr z x)
    · rw [nilSeq_single_neg hx] at hn; simp at hn
    · rw [nilSeq_single_pos hx, List.mem_singleton] at hn
      subst hn
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  | cons x heq rest ih =>
    by_cases hx : SameSCC z (ell z x) (rr z x)
    · rw [nilSeq_cons_neg x heq rest hx] at hn
      obtain ⟨hL, hR⟩ := ih hn
      refine ⟨Or.inr ?_, hR⟩
      rcases hL with rfl | ⟨⟨wL⟩⟩
      · exact ⟨heq ▸ GWalk.single x⟩
      · exact ⟨GWalk.cons x heq wL⟩
    · rw [nilSeq_cons_pos x heq rest hx, List.mem_cons] at hn
      rcases hn with rfl | h2
      · exact ⟨Or.inl rfl, Or.inr ⟨heq ▸ rest⟩⟩
      · obtain ⟨hL, hR⟩ := ih h2
        refine ⟨Or.inr ?_, hR⟩
        rcases hL with rfl | ⟨⟨wL⟩⟩
        · exact ⟨heq ▸ GWalk.single x⟩
        · exact ⟨GWalk.cons x heq wL⟩

theorem GWalk.nilSeq_nodup {z : Q} {u v : GammaVertex z} (w : GWalk z u v) :
    w.nilSeq.Nodup := by
  induction w with
  | single x =>
    by_cases hx : SameSCC z (ell z x) (rr z x)
    · rw [nilSeq_single_neg hx]; exact List.nodup_nil
    · rw [nilSeq_single_pos hx]; simp
  | cons x heq rest ih =>
    by_cases hx : SameSCC z (ell z x) (rr z x)
    · rw [nilSeq_cons_neg x heq rest hx]; exact ih
    · rw [nilSeq_cons_pos x heq rest hx, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      obtain ⟨hL, _⟩ := rest.reach_of_mem_nilSeq hmem
      rcases hL with h | ⟨⟨wL⟩⟩
      · exact hx (Or.inl (heq.trans h).symm)
      · exact hx (Or.inr ⟨⟨GWalk.single x⟩, ⟨heq ▸ wL⟩⟩)

theorem GWalk.sameSCC_of_nilSeq_nil {z : Q} {u v : GammaVertex z}
    (w : GWalk z u v) (h : w.nilSeq = []) :
    SameSCC z u v := by
  induction w with
  | single x =>
    by_contra hns
    rw [nilSeq_single_pos hns] at h
    simp at h
  | cons x heq rest ih =>
    have hx : SameSCC z (ell z x) (rr z x) := by
      by_contra hns
      rw [nilSeq_cons_pos x heq rest hns] at h
      simp at h
    rw [nilSeq_cons_neg x heq rest hx] at h
    exact (sccSetoid z).iseqv.trans (heq ▸ hx) (ih h)

def gwalkMap {Γ : Type} [Mul Γ] {z : Q} (γ : Qnz z → Γ) {u v : GammaVertex z} :
    GWalk z u v → Γ
  | .single x => γ x
  | .cons x _ rest => γ x * gwalkMap γ rest

theorem gwalkMap_append {Γ : Type} [Semigroup Γ] {z : Q} (γ : Qnz z → Γ)
    {u v v' w : GammaVertex z} (w1 : GWalk z u v) (h : v = v') (w2 : GWalk z v' w) :
    gwalkMap γ (w1.append h w2) = gwalkMap γ w1 * gwalkMap γ w2 := by
  induction w1 with
  | single _ => rfl
  | cons _ _ rest ih => simp only [GWalk.append, gwalkMap, ih, mul_assoc]

end GraphSCC

/-! ## Section 2. Local Groups and Coordinate Frame (Steps (a)–(c)) -/

section LocalStructure

variable {Q : Type} [Semigroup Q] [Fintype Q]

theorem gwalk_powS_mem {z : Q} {i : GammaVertex z} (w : GWalk z i i) (n : ℕ) :
    ∃ w' : GWalk z i i, w'.prod = powS w.prod n := by
  induction n with
  | zero => exact ⟨w, rfl⟩
  | succ n ih =>
    obtain ⟨w', hw'⟩ := ih
    exact ⟨w'.append rfl w, by rw [GWalk.prod_append, hw']; rfl⟩

theorem dcr_left_id_walk {z : Q} (hdcr : DCR z) {i j : GammaVertex z}
    (w0 : GWalk z i i) (w : GWalk z i j) :
    omegaPow w0.prod * w.prod = w.prod := by
  obtain ⟨y, hy, h | ⟨q, h⟩⟩ := w.prod_starts_left
  · rw [h]; exact (hdcr w0).2.2.1 y hy
  · rw [h, ← mul_assoc, (hdcr w0).2.2.1 y hy]

theorem dcr_right_id_walk {z : Q} (hdcr : DCR z) {i j : GammaVertex z}
    (w0 : GWalk z j j) (w : GWalk z i j) :
    w.prod * omegaPow w0.prod = w.prod := by
  obtain ⟨x, hx, h | ⟨p, h⟩⟩ := w.prod_ends_right
  · rw [h]; exact (hdcr w0).2.2.2 x hx
  · rw [h, mul_assoc, (hdcr w0).2.2.2 x hx]

theorem dcr_omegaPow_eq {z : Q} (hdcr : DCR z) {i : GammaVertex z}
    (w1 w2 : GWalk z i i) :
    omegaPow w1.prod = omegaPow w2.prod := by
  obtain ⟨w1', hw1'⟩ := gwalk_powS_mem w1 (Classical.choose (exists_idempotent_pow w1.prod))
  obtain ⟨w2', hw2'⟩ := gwalk_powS_mem w2 (Classical.choose (exists_idempotent_pow w2.prod))
  have hL : omegaPow w1.prod * omegaPow w2.prod = omegaPow w2.prod := by
    rw [show omegaPow w2.prod = w2'.prod from hw2'.symm]
    exact dcr_left_id_walk hdcr w1 w2'
  have hR : omegaPow w1.prod * omegaPow w2.prod = omegaPow w1.prod := by
    rw [show omegaPow w1.prod = w1'.prod from hw1'.symm]
    exact dcr_right_id_walk hdcr w2 w1'
  exact hR.symm.trans hL

@[ext]
structure LocalGrp (z : Q) (i : GammaVertex z) where
  val : Q
  mem : ∃ w : GWalk z i i, w.prod = val

noncomputable instance (z : Q) (i : GammaVertex z) : Fintype (LocalGrp z i) := by
  classical
  exact Fintype.ofEquiv { q : Q // ∃ w : GWalk z i i, w.prod = q }
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def localIdem (z : Q) (i : GammaVertex z) (hi : Reach z i i) : Q :=
  omegaPow (Classical.choice hi).prod

theorem localIdem_mem {z : Q} {i : GammaVertex z} (hi : Reach z i i) :
    ∃ w : GWalk z i i, w.prod = localIdem z i hi :=
  gwalk_powS_mem (Classical.choice hi) _

theorem localIdem_eq_omegaPow {z : Q} (hdcr : DCR z) {i : GammaVertex z}
    (hi : Reach z i i) (w : GWalk z i i) :
    omegaPow w.prod = localIdem z i hi :=
  dcr_omegaPow_eq hdcr w (Classical.choice hi)

theorem localIdem_mul_left {z : Q} (hdcr : DCR z) {i : GammaVertex z} (hi : Reach z i i)
    (x : Qnz z) (hx : ell z x = i) :
    localIdem z i hi * x.1 = x.1 :=
  (hdcr (Classical.choice hi)).2.2.1 x hx

theorem localIdem_mul_right {z : Q} (hdcr : DCR z) {i : GammaVertex z} (hi : Reach z i i)
    (x : Qnz z) (hx : rr z x = i) :
    x.1 * localIdem z i hi = x.1 :=
  (hdcr (Classical.choice hi)).2.2.2 x hx

@[instance_reducible]
noncomputable def localGrpInstance {z : Q} (hdcr : DCR z) {i : GammaVertex z}
    (hi : Reach z i i) : Group (LocalGrp z i) where
  mul a b := ⟨a.val * b.val, by
    obtain ⟨wa, hwa⟩ := a.mem
    obtain ⟨wb, hwb⟩ := b.mem
    refine ⟨wa.append rfl wb, ?_⟩
    rw [GWalk.prod_append, hwa, hwb]⟩
  mul_assoc a b c := LocalGrp.ext (mul_assoc a.val b.val c.val)
  one := ⟨localIdem z i hi, localIdem_mem hi⟩
  one_mul a := by
    apply LocalGrp.ext
    obtain ⟨wa, hwa⟩ := a.mem
    change localIdem z i hi * a.val = a.val
    rw [← hwa]
    exact dcr_left_id_walk hdcr (Classical.choice hi) wa
  mul_one a := by
    apply LocalGrp.ext
    obtain ⟨wa, hwa⟩ := a.mem
    change a.val * localIdem z i hi = a.val
    rw [← hwa]
    exact dcr_right_id_walk hdcr (Classical.choice hi) wa
  inv a :=
    let n := Classical.choose (exists_idempotent_pow a.val)
    match n with
    | 0 => ⟨localIdem z i hi, localIdem_mem hi⟩
    | k + 1 => ⟨powS a.val k, by
        obtain ⟨wa, hwa⟩ := a.mem
        obtain ⟨w', hw'⟩ := gwalk_powS_mem wa k
        exact ⟨w', by rw [hw', hwa]⟩⟩
  inv_mul_cancel a := by
    apply LocalGrp.ext
    obtain ⟨wa, hwa⟩ := a.mem
    have homega : powS a.val (Classical.choose (exists_idempotent_pow a.val)) =
        localIdem z i hi := by
      change omegaPow a.val = localIdem z i hi
      rw [← hwa]
      exact localIdem_eq_omegaPow hdcr hi wa
    dsimp only
    generalize hidx : Classical.choose (exists_idempotent_pow a.val) = n at homega ⊢
    cases n with
    | zero =>
      change localIdem z i hi * a.val = localIdem z i hi
      rw [← hwa]
      change omegaPow (Classical.choice hi).prod * wa.prod = localIdem z i hi
      rw [dcr_left_id_walk hdcr (Classical.choice hi) wa]
      simpa using (hwa.trans homega)
    | succ k =>
      change powS a.val k * a.val = localIdem z i hi
      exact homega

noncomputable def frameData {z : Q} (hdcr : DCR z) (α : NontrivSCC z)
    (i : GammaVertex z) (hi : sccMk z i = α.1) :
    { p : Q × Q //
      (∃ wu : GWalk z (sccBase α) i, wu.prod = p.1) ∧
      (∃ wv : GWalk z i (sccBase α), wv.prod = p.2) ∧
      p.1 * p.2 = localIdem z (sccBase α) (sccBase_reach α) ∧
      p.2 * p.1 = localIdem z i (by
        have h := reach_of_sameSCC_and_loop
          (sccMk_eq_iff.mp ((sccBase_mk α).trans hi.symm)) (sccBase_reach α)
        exact ⟨(Classical.choice h.2).append rfl (Classical.choice h.1)⟩) } := by
  letI : Group (LocalGrp z (sccBase α)) := localGrpInstance hdcr (sccBase_reach α)
  have hreach := reach_of_sameSCC_and_loop
    (sccMk_eq_iff.mp ((sccBase_mk α).trans hi.symm)) (sccBase_reach α)
  have hi_loop : Reach z i i := ⟨(Classical.choice hreach.2).append rfl (Classical.choice hreach.1)⟩
  let wu : GWalk z (sccBase α) i := Classical.choice hreach.1
  let wv0 : GWalk z i (sccBase α) := Classical.choice hreach.2
  let uv : LocalGrp z (sccBase α) :=
    ⟨wu.prod * wv0.prod, ⟨wu.append rfl wv0, GWalk.prod_append wu rfl wv0⟩⟩
  let inv_uv : LocalGrp z (sccBase α) := uv⁻¹
  let winv : GWalk z (sccBase α) (sccBase α) := Classical.choose inv_uv.mem
  have hwinv : winv.prod = inv_uv.val := Classical.choose_spec inv_uv.mem
  let wv : GWalk z i (sccBase α) := wv0.append rfl winv
  have huv : wu.prod * wv.prod = localIdem z (sccBase α) (sccBase_reach α) := by
    have hmul : (uv * inv_uv).val = (1 : LocalGrp z (sccBase α)).val := by
      rw [mul_inv_cancel]
    calc wu.prod * wv.prod
        = wu.prod * (wv0.prod * winv.prod) := by rw [GWalk.prod_append]
      _ = (wu.prod * wv0.prod) * inv_uv.val := by rw [hwinv, mul_assoc]
      _ = (uv * inv_uv).val := rfl
      _ = localIdem z (sccBase α) (sccBase_reach α) := hmul
  have hvu : wv.prod * wu.prod = localIdem z i hi_loop := by
    let wloop : GWalk z i i := wv.append rfl wu
    have hidem : wloop.prod * wloop.prod = wloop.prod := by
      rw [GWalk.prod_append]
      calc (wv.prod * wu.prod) * (wv.prod * wu.prod)
          = wv.prod * ((wu.prod * wv.prod) * wu.prod) := by simp only [mul_assoc]
        _ = wv.prod * (localIdem z (sccBase α) (sccBase_reach α) * wu.prod) := by rw [huv]
        _ = wv.prod * wu.prod := by
            rw [localIdem, dcr_left_id_walk hdcr (Classical.choice (sccBase_reach α)) wu]
    calc wv.prod * wu.prod
        = wloop.prod := (GWalk.prod_append wv rfl wu).symm
      _ = omegaPow wloop.prod := (omegaPow_of_idem hidem).symm
      _ = localIdem z i hi_loop := localIdem_eq_omegaPow hdcr hi_loop wloop
  exact ⟨(wu.prod, wv.prod), ⟨wu, rfl⟩, ⟨wv, rfl⟩, huv, hvu⟩

noncomputable abbrev frameU {z : Q} (hdcr : DCR z) (α : NontrivSCC z)
    (i : GammaVertex z) (hi : sccMk z i = α.1) : Q :=
  (frameData hdcr α i hi).1.1

noncomputable abbrev frameV {z : Q} (hdcr : DCR z) (α : NontrivSCC z)
    (i : GammaVertex z) (hi : sccMk z i = α.1) : Q :=
  (frameData hdcr α i hi).1.2

theorem frameV_mul_frameU_mul_left {z : Q} (hdcr : DCR z) (α : NontrivSCC z)
    (x : Qnz z) (hl : sccMk z (ell z x) = α.1) :
    (frameV hdcr α (ell z x) hl * frameU hdcr α (ell z x) hl) * x.1 = x.1 := by
  rw [(frameData hdcr α (ell z x) hl).2.2.2.2]
  exact localIdem_mul_left hdcr _ x rfl

theorem mul_frameV_mul_frameU_right {z : Q} (hdcr : DCR z) (α : NontrivSCC z)
    (x : Qnz z) (hr : sccMk z (rr z x) = α.1) :
    x.1 * (frameV hdcr α (rr z x) hr * frameU hdcr α (rr z x) hr) = x.1 := by
  rw [(frameData hdcr α (rr z x) hr).2.2.2.2]
  exact localIdem_mul_right hdcr _ x rfl

noncomputable def etaEdge {z : Q} (hdcr : DCR z) (α : NontrivSCC z)
    (x : Qnz z) (hl : sccMk z (ell z x) = α.1) (hr : sccMk z (rr z x) = α.1) :
    LocalGrp z (sccBase α) where
  val := frameU hdcr α (ell z x) hl * x.1 * frameV hdcr α (rr z x) hr
  mem := by
    obtain ⟨wu, hwu⟩ := (frameData hdcr α (ell z x) hl).2.1
    obtain ⟨wv, hwv⟩ := (frameData hdcr α (rr z x) hr).2.2.1
    refine ⟨wu.append rfl (GWalk.cons x rfl wv), ?_⟩
    rw [GWalk.prod_append, GWalk.prod, hwu, hwv, mul_assoc]

end LocalStructure

/-! ## Section 3. First Cross-SCC Edge Decomposition (`OptIntra` / `OptWalk`) -/

section WalkSplitting

variable {Q : Type} [Semigroup Q]

inductive OptIntra (z : Q) (u v : GammaVertex z) : Type
  | empty (h : u = v) : OptIntra z u v
  | walk (w : GWalk z u v) (hnull : w.nilSeq = []) : OptIntra z u v

inductive OptWalk (z : Q) (u v : GammaVertex z) : Type
  | empty (h : u = v) : OptWalk z u v
  | walk (w : GWalk z u v) : OptWalk z u v

def OptIntra.mulLeft {z : Q} {u v : GammaVertex z} (x : Q) : OptIntra z u v → Q
  | .empty _ => x
  | .walk w _ => w.prod * x

def OptWalk.mulRight {z : Q} {u v : GammaVertex z} (x : Q) : OptWalk z u v → Q
  | .empty _ => x
  | .walk w => x * w.prod

theorem opt_mul_comm {z : Q} {u v v' w : GammaVertex z}
    (p : OptIntra z u v) (q : OptWalk z v' w) (x : Q) :
    p.mulLeft (q.mulRight x) = q.mulRight (p.mulLeft x) := by
  cases p <;> cases q <;> simp [OptIntra.mulLeft, OptWalk.mulRight, mul_assoc]

def OptIntra.gamma {Γ : Type} [Monoid Γ] {z : Q} (γ : Qnz z → Γ)
    {u v : GammaVertex z} : OptIntra z u v → Γ
  | .empty _ => 1
  | .walk w _ => gwalkMap γ w

def OptWalk.gamma {Γ : Type} [Monoid Γ] {z : Q} (γ : Qnz z → Γ)
    {u v : GammaVertex z} : OptWalk z u v → Γ
  | .empty _ => 1
  | .walk w => gwalkMap γ w

noncomputable def OptWalk.nilSeq {z : Q} {u v : GammaVertex z} :
    OptWalk z u v → List (Nnil z)
  | .empty _ => []
  | .walk w => w.nilSeq

def OptIntra.cons {z : Q} {u v : GammaVertex z}
    (x : Qnz z) (heq : rr z x = u) (hs : SameSCC z (ell z x) (rr z x))
    (p : OptIntra z u v) : OptIntra z (ell z x) v :=
  match p with
  | .empty h =>
    let hrr : rr z x = v := heq.trans h
    .walk (hrr ▸ GWalk.single x) (by
      cases hrr
      exact nilSeq_single_neg hs)
  | .walk w hw =>
    .walk (.cons x heq w) (by
      rw [nilSeq_cons_neg x heq w hs, hw])

theorem OptIntra.cons_mulLeft {z : Q} {u v : GammaVertex z}
    (x : Qnz z) (heq : rr z x = u) (hs : SameSCC z (ell z x) (rr z x))
    (p : OptIntra z u v) (y : Q) :
    (p.cons x heq hs).mulLeft y = x.1 * p.mulLeft y := by
  cases p with
  | empty h =>
    have hrr : rr z x = v := heq.trans h
    cases hrr
    rfl
  | walk w hw =>
    simp [OptIntra.cons, OptIntra.mulLeft, GWalk.prod, mul_assoc]

theorem OptIntra.cons_gamma {Γ : Type} [Monoid Γ] {z : Q} (γ : Qnz z → Γ)
    {u v : GammaVertex z} (x : Qnz z) (heq : rr z x = u)
    (hs : SameSCC z (ell z x) (rr z x)) (p : OptIntra z u v) :
    (p.cons x heq hs).gamma γ = γ x * p.gamma γ := by
  cases p with
  | empty h =>
    have hrr : rr z x = v := heq.trans h
    cases hrr
    simp [OptIntra.cons, OptIntra.gamma, gwalkMap]
  | walk w hw =>
    simp [OptIntra.cons, OptIntra.gamma, gwalkMap]

structure NilSplit {z : Q} {u v : GammaVertex z} (n : Nnil z) (t : List (Nnil z))
    (w : GWalk z u v) where
  pref : OptIntra z u (ell z n.1)
  suff : OptWalk z (rr z n.1) v
  suff_nil : suff.nilSeq = t
  prod_eq : w.prod = pref.mulLeft (suff.mulRight n.1.1)
  gamma_eq : ∀ {Γ : Type} [Monoid Γ] (γ : Qnz z → Γ),
    gwalkMap γ w = pref.gamma γ * γ n.1 * suff.gamma γ

noncomputable def gwalkSplitFirstNil {z : Q} {u v : GammaVertex z} (w : GWalk z u v) :
    ∀ {n : Nnil z} {t : List (Nnil z)}, w.nilSeq = n :: t → NilSplit n t w := by
  induction w with
  | single x =>
    intro n t hnil
    by_cases hx : SameSCC z (ell z x) (rr z x)
    · rw [nilSeq_single_neg hx] at hnil
      simp at hnil
    · rw [nilSeq_single_pos hx] at hnil
      injection hnil with hn ht
      subst hn; subst ht
      exact ⟨.empty rfl, .empty rfl, rfl, rfl,
        fun γ => by simp [gwalkMap, OptIntra.gamma, OptWalk.gamma]⟩
  | cons x heq rest ih =>
    intro n t hnil
    by_cases hx : SameSCC z (ell z x) (rr z x)
    · rw [nilSeq_cons_neg x heq rest hx] at hnil
      let sp := ih hnil
      refine ⟨sp.pref.cons x heq hx, sp.suff, sp.suff_nil, ?_, ?_⟩
      · rw [OptIntra.cons_mulLeft, ← sp.prod_eq]; rfl
      · intro Γ _ γ
        rw [OptIntra.cons_gamma, mul_assoc, mul_assoc, ← mul_assoc (sp.pref.gamma γ),
            ← sp.gamma_eq γ]
        rfl
    · rw [nilSeq_cons_pos x heq rest hx] at hnil
      injection hnil with hn ht
      subst hn; subst ht; subst heq
      exact ⟨.empty rfl, .walk rest, rfl, rfl,
        fun γ => by simp [gwalkMap, OptIntra.gamma, OptWalk.gamma]⟩

end WalkSplitting

/-! ## Section 4. Explicit Host Group `Γ = (∏_α H_α) × Unil` and Theorem 2.3 -/

class HasDCR {Q : Type} [Semigroup Q] [Fintype Q] (z : Q) : Prop where
  out : DCR z

section WithDCR

variable {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q] {z : Q} [HasDCR z]

noncomputable local instance instNnilFintype : Fintype (Nnil z) := by
  classical
  infer_instance

noncomputable local instance instNnilDecEq : DecidableEq (Nnil z) := Classical.decEq _

noncomputable local instance instNontrivSCCDecEq : DecidableEq (NontrivSCC z) := Classical.decEq _

abbrev BrandtHostGrp (z : Q) :=
  (∀ α : NontrivSCC z, LocalGrp z (sccBase α)) ×
  Unil (nodupFinset (Nnil z))

noncomputable local instance instLocalGrpSCC (α : NontrivSCC z) : Group (LocalGrp z (sccBase α)) :=
  localGrpInstance HasDCR.out (sccBase_reach α)

noncomputable local instance instUnilNnil : Group (Unil (nodupFinset (Nnil z))) :=
  unilGroup (nodupFinset_closed (Nnil z))

noncomputable def gammaEdge (x : Qnz z) : BrandtHostGrp z := by
  classical
  exact
    if h : SameSCC z (ell z x) (rr z x) then
      let α : NontrivSCC z := ⟨sccMk z (ell z x), ⟨ell z x, rfl, loop_of_sameSCC_edge h⟩⟩
      (Function.update 1 α (etaEdge HasDCR.out α x rfl (sccMk_eq_iff.mpr h).symm), 1)
    else
      (1, unilGen ⟨x, h⟩)

theorem gammaEdge_same {x : Qnz z} (h : SameSCC z (ell z x) (rr z x)) :
    let α : NontrivSCC z := ⟨sccMk z (ell z x), ⟨ell z x, rfl, loop_of_sameSCC_edge h⟩⟩
    gammaEdge x =
      (Function.update (1 : ∀ β : NontrivSCC z, LocalGrp z (sccBase β)) α
        (etaEdge HasDCR.out α x rfl (sccMk_eq_iff.mpr h).symm), 1) := by
  unfold gammaEdge; simp [h]

theorem gammaEdge_diff {x : Qnz z} (h : ¬ SameSCC z (ell z x) (rr z x)) :
    gammaEdge x = (1, unilGen ⟨x, h⟩) := by
  unfold gammaEdge; simp [h]

theorem gammaWalk_snd {u v : GammaVertex z} (w : GWalk z u v) :
    (gwalkMap (gammaEdge (z := z)) w).2 =
      (w.nilSeq.map (unilGen (L := nodupFinset (Nnil z)))).prod := by
  induction w with
  | single x =>
    by_cases h : SameSCC z (ell z x) (rr z x)
    · rw [gwalkMap, gammaEdge_same h, nilSeq_single_neg h]; rfl
    · rw [gwalkMap, gammaEdge_diff h, nilSeq_single_pos h]; simp
  | cons x heq rest ih =>
    change (gammaEdge x).2 * (gwalkMap gammaEdge rest).2 = _
    rw [ih]
    by_cases h : SameSCC z (ell z x) (rr z x)
    · rw [gammaEdge_same h, nilSeq_cons_neg x heq rest h]; simp
    · rw [gammaEdge_diff h, nilSeq_cons_pos x heq rest h]; simp

theorem intra_scc_reconstruct (α : NontrivSCC z)
    {u v : GammaVertex z} (w : GWalk z u v) (hnull : w.nilSeq = [])
    (hu : sccMk z u = α.1) (hv : sccMk z v = α.1) :
    frameV HasDCR.out α u hu * ((gwalkMap (gammaEdge (z := z)) w).1 α).val *
      frameU HasDCR.out α v hv = w.prod := by
  induction w with
  | single x =>
    have hs : SameSCC z (ell z x) (rr z x) := GWalk.sameSCC_of_nilSeq_nil (.single x) hnull
    have hα_eq : (⟨sccMk z (ell z x), ⟨ell z x, rfl, loop_of_sameSCC_edge hs⟩⟩ : NontrivSCC z) = α :=
      Subtype.ext hu
    have hval : ((gammaEdge x).1 α).val =
        frameU HasDCR.out α (ell z x) hu * x.1 * frameV HasDCR.out α (rr z x) hv := by
      rw [gammaEdge_same hs]
      dsimp only
      subst hα_eq
      rw [Function.update_self]
      rfl
    change frameV HasDCR.out α (ell z x) hu * ((gammaEdge x).1 α).val *
      frameU HasDCR.out α (rr z x) hv = x.1
    rw [hval]
    calc frameV HasDCR.out α (ell z x) hu *
          (frameU HasDCR.out α (ell z x) hu * x.1 * frameV HasDCR.out α (rr z x) hv) *
          frameU HasDCR.out α (rr z x) hv
        = (frameV HasDCR.out α (ell z x) hu * frameU HasDCR.out α (ell z x) hu) * x.1 *
          (frameV HasDCR.out α (rr z x) hv * frameU HasDCR.out α (rr z x) hv) := by
            simp only [mul_assoc]
      _ = x.1 * (frameV HasDCR.out α (rr z x) hv * frameU HasDCR.out α (rr z x) hv) := by
            rw [frameV_mul_frameU_mul_left HasDCR.out α x hu]
      _ = x.1 := mul_frameV_mul_frameU_right HasDCR.out α x hv
  | cons x heq rest ih =>
    subst heq
    have hs : SameSCC z (ell z x) (rr z x) := by
      by_contra hns
      rw [nilSeq_cons_pos x rfl rest hns] at hnull
      simp at hnull
    rw [nilSeq_cons_neg x rfl rest hs] at hnull
    have hm : sccMk z (rr z x) = α.1 := (sccMk_eq_iff.mpr hs).symm.trans hu
    have hα_eq : (⟨sccMk z (ell z x), ⟨ell z x, rfl, loop_of_sameSCC_edge hs⟩⟩ : NontrivSCC z) = α :=
      Subtype.ext hu
    have hval : ((gammaEdge x).1 α).val =
        frameU HasDCR.out α (ell z x) hu * x.1 * frameV HasDCR.out α (rr z x) hm := by
      rw [gammaEdge_same hs]
      dsimp only
      subst hα_eq
      rw [Function.update_self]
      rfl
    have hih := ih hnull hm hv
    change frameV HasDCR.out α (ell z x) hu *
      (((gammaEdge x).1 α).val * ((gwalkMap gammaEdge rest).1 α).val) *
      frameU HasDCR.out α _ hv = x.1 * rest.prod
    rw [hval]
    calc frameV HasDCR.out α (ell z x) hu *
          ((frameU HasDCR.out α (ell z x) hu * x.1 * frameV HasDCR.out α (rr z x) hm) *
            ((gwalkMap gammaEdge rest).1 α).val) * frameU HasDCR.out α _ hv
        = (frameV HasDCR.out α (ell z x) hu * frameU HasDCR.out α (ell z x) hu) * x.1 *
          (frameV HasDCR.out α (rr z x) hm * ((gwalkMap gammaEdge rest).1 α).val *
            frameU HasDCR.out α _ hv) := by simp only [mul_assoc]
      _ = x.1 * rest.prod := by
            rw [frameV_mul_frameU_mul_left HasDCR.out α x hu, hih]

theorem intra_scc_eq_localIdem (α : NontrivSCC z)
    {u : GammaVertex z} (w : GWalk z u u) (hnull : w.nilSeq = [])
    (hu : sccMk z u = α.1)
    (h1 : (gwalkMap (gammaEdge (z := z)) w).1 α = 1) :
    w.prod = localIdem z u ⟨w⟩ := by
  have hr := intra_scc_reconstruct α w hnull hu hu
  rw [h1] at hr
  have h1val : (1 : LocalGrp z (sccBase α)).val =
      localIdem z (sccBase α) (sccBase_reach α) := rfl
  rw [h1val] at hr
  obtain ⟨wv, hwv⟩ := (frameData HasDCR.out α u hu).2.2.1
  have hmul : frameV HasDCR.out α u hu * localIdem z (sccBase α) (sccBase_reach α) =
      frameV HasDCR.out α u hu := by
    simp only [frameV]
    rw [← hwv, localIdem, dcr_right_id_walk HasDCR.out (Classical.choice (sccBase_reach α)) wv]
  rw [hmul, (frameData HasDCR.out α u hu).2.2.2.2] at hr
  exact hr.symm

theorem intra_scc_other_eq_one {u v : GammaVertex z}
    (w : GWalk z u v) (hnull : w.nilSeq = []) (β : NontrivSCC z) (hne : β.1 ≠ sccMk z u) :
    (gwalkMap (gammaEdge (z := z)) w).1 β = 1 := by
  induction w with
  | single x =>
    have hs : SameSCC z (ell z x) (rr z x) := GWalk.sameSCC_of_nilSeq_nil (.single x) hnull
    rw [gwalkMap, gammaEdge_same hs]
    dsimp only
    have hne' : β ≠ ⟨sccMk z (ell z x), ⟨ell z x, rfl, loop_of_sameSCC_edge hs⟩⟩ :=
      fun h => hne (congrArg Subtype.val h)
    rw [Function.update_of_ne hne']; rfl
  | cons x heq rest ih =>
    subst heq
    have hs : SameSCC z (ell z x) (rr z x) := by
      by_contra hns
      rw [nilSeq_cons_pos x rfl rest hns] at hnull
      simp at hnull
    rw [nilSeq_cons_neg x rfl rest hs] at hnull
    have h1 : (gammaEdge x).1 β = 1 := by
      rw [gammaEdge_same hs]
      dsimp only
      have hne' : β ≠ ⟨sccMk z (ell z x), ⟨ell z x, rfl, loop_of_sameSCC_edge hs⟩⟩ :=
        fun h => hne (congrArg Subtype.val h)
      rw [Function.update_of_ne hne']; rfl
    have hne2 : β.1 ≠ sccMk z (rr z x) := by
      intro h; exact hne (h.trans (sccMk_eq_iff.mpr hs).symm)
    change (gammaEdge x).1 β * (gwalkMap gammaEdge rest).1 β = 1
    rw [h1, ih hnull hne2, one_mul]

theorem optIntra_other_eq_one {u v : GammaVertex z}
    (p : OptIntra z u v) (β : NontrivSCC z) (hne : β.1 ≠ sccMk z v) :
    (p.gamma (gammaEdge (z := z))).1 β = 1 := by
  cases p with
  | empty _ => rfl
  | walk w hnull =>
    have hs : SameSCC z u v := GWalk.sameSCC_of_nilSeq_nil w hnull
    have hne' : β.1 ≠ sccMk z u := fun h => hne (h.trans (sccMk_eq_iff.mpr hs))
    exact intra_scc_other_eq_one w hnull β hne'

theorem after_nil_scc_eq_one (n : Nnil z)
    {u v : GammaVertex z} (w : GWalk z u v)
    (hreach : u = rr z n.1 ∨ Reach z (rr z n.1) u)
    (α : NontrivSCC z) (hα : α.1 = sccMk z (ell z n.1)) :
    (gwalkMap (gammaEdge (z := z)) w).1 α = 1 := by
  have hnot_in : ∀ (x : Qnz z), (ell z x = rr z n.1 ∨ Reach z (rr z n.1) (ell z x)) →
      sccMk z (ell z x) ≠ sccMk z (ell z n.1) := by
    intro x hx heq
    have hs : SameSCC z (ell z x) (ell z n.1) := sccMk_eq_iff.mp heq
    have hback : rr z n.1 = ell z n.1 ∨ Reach z (rr z n.1) (ell z n.1) := by
      rcases hx with hx | ⟨⟨w1⟩⟩
      · rcases hs with h | ⟨h1, _⟩
        · exact Or.inl (hx.symm.trans h)
        · exact Or.inr (hx ▸ h1)
      · rcases hs with h | ⟨⟨w2⟩, _⟩
        · exact Or.inr (h ▸ ⟨w1⟩)
        · exact Or.inr ⟨w1.append rfl w2⟩
    rcases hback with h | h
    · exact n.2 (Or.inl h.symm)
    · exact n.2 (Or.inr ⟨⟨GWalk.single n.1⟩, h⟩)
  induction w with
  | single x =>
    by_cases hs : SameSCC z (ell z x) (rr z x)
    · rw [gwalkMap, gammaEdge_same hs]; dsimp only
      have hne : α ≠ ⟨sccMk z (ell z x), ⟨ell z x, rfl, loop_of_sameSCC_edge hs⟩⟩ :=
        fun h => hnot_in x hreach ((congrArg Subtype.val h).symm.trans hα)
      rw [Function.update_of_ne hne]; rfl
    · rw [gwalkMap, gammaEdge_diff hs]; rfl
  | cons x heq rest ih =>
    subst heq
    have h1 : (gammaEdge x).1 α = 1 := by
      by_cases hs : SameSCC z (ell z x) (rr z x)
      · rw [gammaEdge_same hs]; dsimp only
        have hne : α ≠ ⟨sccMk z (ell z x), ⟨ell z x, rfl, loop_of_sameSCC_edge hs⟩⟩ :=
          fun h => hnot_in x hreach ((congrArg Subtype.val h).symm.trans hα)
        rw [Function.update_of_ne hne]; rfl
      · rw [gammaEdge_diff hs]; rfl
    have hreach2 : rr z x = rr z n.1 ∨ Reach z (rr z n.1) (rr z x) := by
      right
      rcases hreach with h | ⟨⟨w1⟩⟩
      · exact ⟨h ▸ GWalk.single x⟩
      · exact ⟨w1.append rfl (GWalk.single x)⟩
    change (gammaEdge x).1 α * (gwalkMap gammaEdge rest).1 α = 1
    rw [h1, ih hreach2, one_mul]

theorem optWalk_after_nil_eq_one (n : Nnil z) {v : GammaVertex z}
    (q : OptWalk z (rr z n.1) v) (α : NontrivSCC z) (hα : α.1 = sccMk z (ell z n.1)) :
    (q.gamma (gammaEdge (z := z))).1 α = 1 := by
  cases q with
  | empty _ => rfl
  | walk w => exact after_nil_scc_eq_one n w (Or.inl rfl) α hα

theorem optIntra_mulLeft_eq_of_gamma_eq {u : GammaVertex z} (n : Nnil z)
    (p1 p2 : OptIntra z u (ell z n.1))
    (hgam : ∀ α : NontrivSCC z, α.1 = sccMk z (ell z n.1) →
      (p1.gamma (gammaEdge (z := z))).1 α = (p2.gamma (gammaEdge (z := z))).1 α) :
    p1.mulLeft n.1.1 = p2.mulLeft n.1.1 := by
  cases p1 with
  | empty hu =>
    cases hu
    cases p2 with
    | empty _ => rfl
    | walk w2 h2 =>
      let α0 : NontrivSCC z := ⟨sccMk z (ell z n.1), ⟨ell z n.1, rfl, ⟨w2⟩⟩⟩
      have h1 : (gwalkMap gammaEdge w2).1 α0 = 1 := (hgam α0 rfl).symm
      have hidem : w2.prod = localIdem z (ell z n.1) ⟨w2⟩ :=
        intra_scc_eq_localIdem α0 w2 h2 rfl h1
      change n.1.1 = w2.prod * n.1.1
      rw [hidem, localIdem_mul_left HasDCR.out ⟨w2⟩ n.1 rfl]
  | walk w1 h1 =>
    cases p2 with
    | empty hu =>
      cases hu
      let α0 : NontrivSCC z := ⟨sccMk z (ell z n.1), ⟨ell z n.1, rfl, ⟨w1⟩⟩⟩
      have h1' : (gwalkMap gammaEdge w1).1 α0 = 1 := hgam α0 rfl
      have hidem : w1.prod = localIdem z (ell z n.1) ⟨w1⟩ :=
        intra_scc_eq_localIdem α0 w1 h1 rfl h1'
      change w1.prod * n.1.1 = n.1.1
      rw [hidem, localIdem_mul_left HasDCR.out ⟨w1⟩ n.1 rfl]
    | walk w2 h2 =>
      have hs : SameSCC z u (ell z n.1) := GWalk.sameSCC_of_nilSeq_nil w1 h1
      let α0 : NontrivSCC z :=
        ⟨sccMk z (ell z n.1), ⟨ell z n.1, rfl, loop_right_of_sameSCC_walk hs w1⟩⟩
      have hu : sccMk z u = α0.1 := sccMk_eq_iff.mpr hs
      have hr1 := intra_scc_reconstruct α0 w1 h1 hu rfl
      have hr2 := intra_scc_reconstruct α0 w2 h2 hu rfl
      have hgam' : (gwalkMap gammaEdge w1).1 α0 = (gwalkMap gammaEdge w2).1 α0 := by
        simpa [OptIntra.gamma] using hgam α0 rfl
      have hpeq : w1.prod = w2.prod := by rw [← hr1, ← hr2, hgam']
      change w1.prod * n.1.1 = w2.prod * n.1.1
      rw [hpeq]

theorem gammaWalk_prod_eq_of_fst_eq :
    ∀ (s : List (Nnil z)) {u v : GammaVertex z} (w1 w2 : GWalk z u v),
      w1.nilSeq = s → w2.nilSeq = s →
      (gwalkMap (gammaEdge (z := z)) w1).1 = (gwalkMap (gammaEdge (z := z)) w2).1 →
      w1.prod = w2.prod := by
  intro s
  induction s with
  | nil =>
    intro u v w1 w2 h1 h2 hgam
    have hs : SameSCC z u v := GWalk.sameSCC_of_nilSeq_nil w1 h1
    let α : NontrivSCC z := ⟨sccMk z v, ⟨v, rfl, loop_right_of_sameSCC_walk hs w1⟩⟩
    have hu : sccMk z u = α.1 := sccMk_eq_iff.mpr hs
    have hr1 := intra_scc_reconstruct α w1 h1 hu rfl
    have hr2 := intra_scc_reconstruct α w2 h2 hu rfl
    rw [← hr1, ← hr2, congrFun hgam α]
  | cons n t ih =>
    intro u v w1 w2 h1 h2 hgam
    let sp1 := gwalkSplitFirstNil w1 h1
    let sp2 := gwalkSplitFirstNil w2 h2
    have hn_fst : (gammaEdge n.1).1 = 1 := by
      rw [gammaEdge_diff n.2]
    have hg1 : ∀ β : NontrivSCC z, (gwalkMap gammaEdge w1).1 β =
        (sp1.pref.gamma gammaEdge).1 β * (sp1.suff.gamma gammaEdge).1 β := by
      intro β
      have h := congrFun (congrArg Prod.fst (sp1.gamma_eq gammaEdge)) β
      change (gwalkMap gammaEdge w1).1 β =
        (sp1.pref.gamma gammaEdge).1 β * (gammaEdge n.1).1 β * (sp1.suff.gamma gammaEdge).1 β at h
      rw [hn_fst, Pi.one_apply, mul_one] at h
      exact h
    have hg2 : ∀ β : NontrivSCC z, (gwalkMap gammaEdge w2).1 β =
        (sp2.pref.gamma gammaEdge).1 β * (sp2.suff.gamma gammaEdge).1 β := by
      intro β
      have h := congrFun (congrArg Prod.fst (sp2.gamma_eq gammaEdge)) β
      change (gwalkMap gammaEdge w2).1 β =
        (sp2.pref.gamma gammaEdge).1 β * (gammaEdge n.1).1 β * (sp2.suff.gamma gammaEdge).1 β at h
      rw [hn_fst, Pi.one_apply, mul_one] at h
      exact h
    have hpref_eq : sp1.pref.mulLeft n.1.1 = sp2.pref.mulLeft n.1.1 := by
      apply optIntra_mulLeft_eq_of_gamma_eq n sp1.pref sp2.pref
      intro α hα
      have h := congrFun hgam α
      rw [hg1 α, hg2 α, optWalk_after_nil_eq_one n sp1.suff α hα,
          optWalk_after_nil_eq_one n sp2.suff α hα, mul_one, mul_one] at h
      exact h
    have hsuff_gam : ∀ β : NontrivSCC z,
        (sp1.suff.gamma gammaEdge).1 β = (sp2.suff.gamma gammaEdge).1 β := by
      intro β
      by_cases hβ : β.1 = sccMk z (ell z n.1)
      · rw [optWalk_after_nil_eq_one n sp1.suff β hβ, optWalk_after_nil_eq_one n sp2.suff β hβ]
      · have h := congrFun hgam β
        rw [hg1 β, hg2 β, optIntra_other_eq_one sp1.pref β hβ,
            optIntra_other_eq_one sp2.pref β hβ, one_mul, one_mul] at h
        exact h
    have hsuff_eq : sp1.suff.mulRight n.1.1 = sp2.suff.mulRight n.1.1 := by
      cases hs1 : sp1.suff with
      | empty hrr =>
        cases hrr
        cases hs2 : sp2.suff with
        | empty _ => rfl
        | walk q2 =>
          have hq2_nil : q2.nilSeq = [] := by
            have h1' := sp1.suff_nil; rw [hs1] at h1'
            have h2' := sp2.suff_nil; rw [hs2] at h2'
            exact h2'.trans h1'.symm
          let α1 : NontrivSCC z := ⟨sccMk z (rr z n.1), ⟨rr z n.1, rfl, ⟨q2⟩⟩⟩
          have hq2_1 : (gwalkMap gammaEdge q2).1 α1 = 1 := by
            have h := hsuff_gam α1; rw [hs1, hs2] at h; exact h.symm
          have hidem : q2.prod = localIdem z (rr z n.1) ⟨q2⟩ :=
            intra_scc_eq_localIdem α1 q2 hq2_nil rfl hq2_1
          change n.1.1 = n.1.1 * q2.prod
          rw [hidem, localIdem_mul_right HasDCR.out ⟨q2⟩ n.1 rfl]
      | walk q1 =>
        cases hs2 : sp2.suff with
        | empty hrr =>
          cases hrr
          have hq1_nil : q1.nilSeq = [] := by
            have h1' := sp1.suff_nil; rw [hs1] at h1'
            have h2' := sp2.suff_nil; rw [hs2] at h2'
            exact h1'.trans h2'.symm
          let α1 : NontrivSCC z := ⟨sccMk z (rr z n.1), ⟨rr z n.1, rfl, ⟨q1⟩⟩⟩
          have hq1_1 : (gwalkMap gammaEdge q1).1 α1 = 1 := by
            have h := hsuff_gam α1; rw [hs1, hs2] at h; exact h
          have hidem : q1.prod = localIdem z (rr z n.1) ⟨q1⟩ :=
            intra_scc_eq_localIdem α1 q1 hq1_nil rfl hq1_1
          change n.1.1 * q1.prod = n.1.1
          rw [hidem, localIdem_mul_right HasDCR.out ⟨q1⟩ n.1 rfl]
        | walk q2 =>
          have hq1_nil : q1.nilSeq = t := by have h := sp1.suff_nil; rw [hs1] at h; exact h
          have hq2_nil : q2.nilSeq = t := by have h := sp2.suff_nil; rw [hs2] at h; exact h
          have hq_gam : (gwalkMap gammaEdge q1).1 = (gwalkMap gammaEdge q2).1 := by
            funext β
            have h := hsuff_gam β; rw [hs1, hs2] at h; exact h
          change n.1.1 * q1.prod = n.1.1 * q2.prod
          rw [ih q1 q2 hq1_nil hq2_nil hq_gam]
    rw [sp1.prod_eq, sp2.prod_eq, hsuff_eq, opt_mul_comm sp1.pref sp2.suff,
        hpref_eq, ← opt_mul_comm sp2.pref sp2.suff]

theorem gammaWalk_injective {u v : GammaVertex z}
    (w1 w2 : GWalk z u v)
    (hgam : gwalkMap (gammaEdge (z := z)) w1 = gwalkMap (gammaEdge (z := z)) w2) :
    w1.prod = w2.prod := by
  have hsnd : (w1.nilSeq.map (unilGen (L := nodupFinset (Nnil z)))).prod =
      (w2.nilSeq.map (unilGen (L := nodupFinset (Nnil z)))).prod := by
    rw [← gammaWalk_snd w1, ← gammaWalk_snd w2, hgam]
  have hnil : w1.nilSeq = w2.nilSeq :=
    unil_prod_injective (nodupFinset_closed (Nnil z))
      (mem_nodupFinset.mpr w1.nilSeq_nodup)
      (mem_nodupFinset.mpr w2.nilSeq_nodup)
      hsnd
  exact gammaWalk_prod_eq_of_fst_eq w1.nilSeq w1 w2 rfl hnil.symm
    (congrArg Prod.fst hgam)

theorem gwalk_prod_eq_of_gamma_eq {u v u' v' : GammaVertex z}
    (hu : u' = u) (hv : v' = v) (w' : GWalk z u' v') (w : GWalk z u v)
    (hgam : gwalkMap (gammaEdge (z := z)) w' = gwalkMap (gammaEdge (z := z)) w) :
    w'.prod = w.prod := by
  subst hu; subst hv
  exact gammaWalk_injective w' w hgam

theorem theorem_2_3_sufficiency_inst (hz : IsZero z) : InDBclass Q := by
  classical
  by_cases hne : Nonempty (Qnz z)
  · obtain ⟨x₀⟩ := hne
    have : Nonempty (GammaVertex z) := ⟨ell z x₀⟩
    have : Fintype (GammaVertex z) := Quotient.fintype (gammaSetoid z)
    have : Fintype (SCC z) := Quotient.fintype (sccSetoid z)
    have : Fintype (BrandtHostGrp z) := inferInstance
    let T : Subsemigroup (Rees0 (GammaVertex z) (BrandtHostGrp z) (GammaVertex z)
        (brandtP (GammaVertex z))) :=
      { carrier := { s | s.val = none ∨
          ∃ (u v : GammaVertex z) (g : BrandtHostGrp z),
            s.val = some (u, g, v) ∧ ∃ w : GWalk z u v, gwalkMap gammaEdge w = g }
        mul_mem' := by
          rintro s1 s2 (h1 | ⟨u, v, g1, h1, w1, hg1⟩) (h2 | ⟨v', w, g2, h2, w2, hg2⟩)
          · left; change (reesMul s1 s2).val = none; simp [reesMul, h1]
          · left; change (reesMul s1 s2).val = none; simp [reesMul, h1]
          · left; change (reesMul s1 s2).val = none; simp [reesMul, h1, h2]
          · by_cases hv : v = v'
            · right
              refine ⟨u, w, g1 * g2, ?_, w1.append hv w2, ?_⟩
              · change (reesMul s1 s2).val = some (u, g1 * g2, w)
                simp [reesMul, h1, h2, brandtP, hv]
              · rw [gwalkMap_append, hg1, hg2]
            · left
              change (reesMul s1 s2).val = none
              simp [reesMul, h1, h2, brandtP, hv] }
    let phi : T → Q := fun t =>
      if h : ∃ (u v : GammaVertex z) (g : BrandtHostGrp z),
          t.1.val = some (u, g, v) ∧ ∃ w : GWalk z u v, gwalkMap gammaEdge w = g
      then (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2).prod
      else z
    have phi_eq : ∀ {t : T} {u v : GammaVertex z} {g : BrandtHostGrp z}
        (ht : t.1.val = some (u, g, v)) (w : GWalk z u v)
        (hg : gwalkMap gammaEdge w = g), phi t = w.prod := by
      intro t u v g ht w hg
      have hex : ∃ (u' v' : GammaVertex z) (g' : BrandtHostGrp z),
          t.1.val = some (u', g', v') ∧ ∃ w' : GWalk z u' v', gwalkMap gammaEdge w' = g' :=
        ⟨u, v, g, ht, w, hg⟩
      change (if h : _ then _ else z) = w.prod
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      have hEq := hspec.1.symm.trans ht
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      exact gwalk_prod_eq_of_gamma_eq hEq.1 hEq.2.2 _ w
        ((Classical.choose_spec hspec.2).trans (hEq.2.1.trans hg.symm))
    have phi_none : ∀ {t : T}, t.1.val = none → phi t = z := by
      intro t ht
      change (if h : _ then _ else z) = z
      have hneg : ¬ ∃ (u v : GammaVertex z) (g : BrandtHostGrp z),
          t.1.val = some (u, g, v) ∧ ∃ w : GWalk z u v, gwalkMap gammaEdge w = g := by
        rintro ⟨u, v, g, h, _⟩
        rw [ht] at h; simp at h
      simp only [hneg, ↓reduceDIte]
    refine ⟨GammaVertex z, BrandtHostGrp z, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, T, ⟨phi, ?_⟩, ?_⟩
    · intro t1 t2
      rcases t1.2 with h1 | ⟨u, v, g1, h1, w1, hg1⟩
      · have h12 : (t1 * t2).1.val = none := by
          change (reesMul t1.1 t2.1).val = none; simp [reesMul, h1]
        rw [phi_none h12, phi_none h1, (hz _).1]
      · rcases t2.2 with h2 | ⟨v', w, g2, h2, w2, hg2⟩
        · have h12 : (t1 * t2).1.val = none := by
            change (reesMul t1.1 t2.1).val = none; simp [reesMul, h1, h2]
          rw [phi_none h12, phi_none h2, (hz _).2]
        · rw [phi_eq h1 w1 hg1, phi_eq h2 w2 hg2]
          by_cases hv : v = v'
          · have h12 : (t1 * t2).1.val = some (u, g1 * g2, w) := by
              change (reesMul t1.1 t2.1).val = some (u, g1 * g2, w)
              simp [reesMul, h1, h2, brandtP, hv]
            rw [phi_eq h12 (w1.append hv w2) (by rw [gwalkMap_append, hg1, hg2]),
                GWalk.prod_append]
          · have h12 : (t1 * t2).1.val = none := by
              change (reesMul t1.1 t2.1).val = none
              simp [reesMul, h1, h2, brandtP, hv]
            rw [phi_none h12, GWalk.prod_mul_eq_zero hz w1 w2 hv]
    · intro q
      by_cases hq : q = z
      · refine ⟨⟨⟨none⟩, Or.inl rfl⟩, ?_⟩
        rw [hq]; exact phi_none rfl
      · let x : Qnz z := ⟨q, hq⟩
        let t : T := ⟨⟨some (ell z x, gammaEdge x, rr z x)⟩,
          Or.inr ⟨ell z x, rr z x, gammaEdge x, rfl, .single x, rfl⟩⟩
        exact ⟨t, phi_eq rfl (.single x) rfl⟩
  · let T0 : Subsemigroup (Rees0 Unit Unit Unit (brandtP Unit)) :=
      { carrier := {⟨none⟩}
        mul_mem' := by rintro a b rfl rfl; rfl }
    refine ⟨Unit, Unit, inferInstance, inferInstance, ⟨()⟩, inferInstance, inferInstance, T0,
      ⟨fun _ => z, fun _ _ => ((hz z).1).symm⟩, ?_⟩
    intro q
    have hqz : q = z := by
      by_contra hq; exact hne ⟨⟨q, hq⟩⟩
    exact ⟨⟨⟨none⟩, rfl⟩, hqz.symm⟩

end WithDCR

theorem theorem_2_3_sufficiency {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q]
    {z : Q} (hz : IsZero z) (hdcr : DCR z) : InDBclass Q := by
  haveI : HasDCR z := ⟨hdcr⟩
  exact theorem_2_3_sufficiency_inst hz

/-- **Theorem 2.3 (Full Iff)**: General finite Brandt semigroup divisors with zero. -/
theorem theorem_2_3 {Q : Type} [Semigroup Q] [Fintype Q] [DecidableEq Q]
    {z : Q} (hz : IsZero z) :
    InDBclass Q ↔ DCR z :=
  ⟨theorem_2_3_necessity hz, theorem_2_3_sufficiency hz⟩

end DivisorCore
