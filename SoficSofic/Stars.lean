/- The topology of the model `K_E = Φ(Y) ⊆ T`: stars are the components, and a star with
`2|C|` arms is recognised by the cut invariant. -/
import SoficSofic.Geom
import SoficSofic.Cut

namespace SoficSofic
namespace Star

open Topology Set

set_option linter.deprecated false

variable {e : AESCode} (he : e.Nice)

/-- points of the model -/
noncomputable abbrev P (e : AESCode) (w : List ℕ) (t : ℝ) : T := Pt (cr e) id w t

noncomputable def Kset : Set T := Set.range (Φbar he (goodLabels_cr he))

lemma mem_Kset {p : T} :
    p ∈ Kset he ↔ p = 0 ∨ ∃ w ∈ e.D, ∃ t ∈ Icc (0 : ℝ) 1, p = P e w t := by
  unfold Kset; rw [range_Φbar]; simp only [mem_union, mem_singleton_iff, mem_setOf_eq]

lemma P_eq {w w' : List ℕ} {t t' : ℝ} :
    P e w t = P e w' t' ↔ cr e w = cr e w' ∧ ((w = w' ∧ t = t') ∨ (t = 1 / 2 ∧ t' = 1 / 2)) :=
  Pt_eq_iff id

lemma P_fst (w : List ℕ) (t : ℝ) (c : List ℕ) : (P e w t c).1 = if cr e w = c then 1 else 0 := rfl
lemma P_snd (w : List ℕ) (t : ℝ) (u : List ℕ) : (P e w t u).2 = if w = u then t - 1 / 2 else 0 := rfl

/-- clamping to `[0,1]` -/
noncomputable def clamp (t : ℝ) : ℝ := max 0 (min 1 t)
lemma clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  unfold clamp; rw [min_eq_right ht.2, max_eq_right ht.1]
lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

abbrev X := ↥(Kset he)

/-- the arc of `w` as a path in the model -/
noncomputable def γ {w : List ℕ} (hw : w ∈ e.D) (t : ℝ) : X he :=
  ⟨P e w (clamp t), (mem_Kset he).2 (Or.inr ⟨w, hw, _, clamp_mem t, rfl⟩)⟩

lemma γ_val {w : List ℕ} (hw : w ∈ e.D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (γ he hw t).1 = P e w t := by simp [γ, clamp_of_mem ht]

lemma continuous_γ {w : List ℕ} (hw : w ∈ e.D) : Continuous (γ he hw) :=
  ((continuous_Pt _ _ w).comp continuous_clamp).subtype_mk _

noncomputable def o : X he := ⟨0, (mem_Kset he).2 (Or.inl rfl)⟩

def starK (c : List ℕ) : Set (X he) := {p | 1 / 2 < (p.1 c).1}

lemma mem_starK {c : List ℕ} {p : X he} :
    p ∈ starK he c ↔ ∃ w ∈ e.D, cr e w = c ∧ ∃ t ∈ Icc (0 : ℝ) 1, p.1 = P e w t := by
  unfold starK
  simp only [mem_setOf_eq]
  constructor
  · intro h
    rcases (mem_Kset he).1 p.2 with h0 | ⟨w, hw, t, ht, hp⟩
    · rw [h0] at h; norm_num at h
    · rw [hp, P_fst] at h
      split_ifs at h with hc
      · exact ⟨w, hw, hc, t, ht, hp⟩
      · norm_num at h
  · rintro ⟨w, hw, rfl, t, ht, hp⟩
    rw [hp, P_fst, if_pos rfl]; norm_num

lemma o_not_mem (c : List ℕ) : o he ∉ starK he c := by
  simp [starK, o]

lemma continuous_coord1 (c : List ℕ) : Continuous fun p : X he => (p.1 c).1 :=
  continuous_fst.comp ((continuous_apply c).comp continuous_subtype_val)

lemma continuous_coord2 (c : List ℕ) : Continuous fun p : X he => (p.1 c).2 :=
  continuous_snd.comp ((continuous_apply c).comp continuous_subtype_val)

lemma starK_clopen (c : List ℕ) : IsClopen (starK he c) := by
  constructor
  · have : starK he c = {p : X he | 1 / 2 ≤ (p.1 c).1} := by
      ext p
      simp only [starK, mem_setOf_eq]
      constructor
      · exact le_of_lt
      · intro h
        rcases (mem_Kset he).1 p.2 with h0 | ⟨w, hw, t, ht, hp⟩
        · rw [h0] at h ⊢; norm_num at h
        · rw [hp, P_fst] at h ⊢
          split_ifs at h ⊢ with hh
          · norm_num
          · norm_num at h
    rw [this]
    exact isClosed_le continuous_const (continuous_coord1 he c)
  · exact isOpen_lt continuous_const (continuous_coord1 he c)

lemma γ_mem {w : List ℕ} (hw : w ∈ e.D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ he hw t ∈ starK he (cr e w) :=
  (mem_starK he).2 ⟨w, hw, rfl, t, ht, γ_val he hw ht⟩

lemma γ_half {w v : List ℕ} (hw : w ∈ e.D) (hv : v ∈ e.D) (h : cr e w = cr e v) :
    γ he hw (1 / 2) = γ he hv (1 / 2) := by
  apply Subtype.ext
  rw [γ_val he hw ⟨by norm_num, by norm_num⟩, γ_val he hv ⟨by norm_num, by norm_num⟩]
  exact P_eq.2 ⟨h, Or.inr ⟨rfl, rfl⟩⟩

lemma starK_eq {w : List ℕ} (hw : w ∈ e.D) :
    starK he (cr e w) = ⋃ v : {v // v ∈ e.D ∧ cr e v = cr e w}, γ he v.2.1 '' Icc 0 1 := by
  ext p
  rw [mem_starK, mem_iUnion]
  constructor
  · rintro ⟨v, hv, hc, t, ht, hp⟩
    exact ⟨⟨v, hv, hc⟩, t, ht, Subtype.ext (by rw [γ_val he hv ht, hp])⟩
  · rintro ⟨⟨v, hv, hc⟩, t, ht, rfl⟩
    exact ⟨v, hv, hc, t, ht, γ_val he hv ht⟩

lemma starK_preconn {w : List ℕ} (hw : w ∈ e.D) : IsPreconnected (starK he (cr e w)) := by
  rw [starK_eq he hw]
  apply isPreconnected_iUnion
  · refine ⟨γ he hw (1 / 2), mem_iInter.2 fun v => ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    exact γ_half he v.2.1 hw v.2.2
  · intro v
    exact isPreconnected_Icc.image _ (continuous_γ he _).continuousOn

lemma comp_star {c : List ℕ} {p : X he} (hp : p ∈ starK he c) :
    connectedComponent p = starK he c := by
  obtain ⟨w, hw, rfl, -, -, -⟩ := (mem_starK he).1 hp
  exact Subset.antisymm ((starK_clopen he _).connectedComponent_subset hp)
    ((starK_preconn he hw).subset_connectedComponent hp)

lemma ne_o {p : X he} (hp : p ≠ o he) : ∃ w ∈ e.D, p ∈ starK he (cr e w) := by
  rcases (mem_Kset he).1 p.2 with h0 | ⟨w, hw, t, ht, h⟩
  · exact absurd (Subtype.ext h0) hp
  · exact ⟨w, hw, (mem_starK he).2 ⟨w, hw, rfl, t, ht, h⟩⟩

lemma comp_o : connectedComponent (o he) = {o he} := by
  ext q
  constructor
  · intro hq
    by_contra hne
    obtain ⟨w, hw, hqs⟩ := ne_o he hne
    have h1 := connectedComponent_eq hq
    rw [comp_star he hqs] at h1
    exact o_not_mem he _ (h1 ▸ mem_connectedComponent)
  · rintro rfl; exact mem_connectedComponent

lemma γ01_ne {w : List ℕ} (hw : w ∈ e.D) : γ he hw 0 ≠ γ he hw 1 := by
  intro h
  have := congrArg Subtype.val h
  rw [γ_val he hw ⟨le_rfl, zero_le_one⟩, γ_val he hw ⟨zero_le_one, le_rfl⟩, P_eq] at this
  rcases this.2 with ⟨-, h⟩ | ⟨h, -⟩ <;> norm_num at h

/-! ### Counting arms -/

/-- the class of `w` -/
def Cl (e : AESCode) (w : List ℕ) : Type := {v // v ∈ e.D ∧ e.E w v}

lemma finite_D_len (e : AESCode) (n : ℕ) : {u | u ∈ e.D ∧ u.length = n}.Finite := by
  let M := (sig e).sum + 1
  refine ((List.finite_length_eq (Fin M) n).image (List.map Fin.val)).subset ?_
  rintro u ⟨hu, hl⟩
  have hlt : ∀ a ∈ u, a < M := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := List.le_sum_of_mem (D_letters hu hi)
    omega
  refine ⟨u.pmap (fun a ha => (⟨a, ha⟩ : Fin M)) hlt, by simp [hl], ?_⟩
  simp [List.map_pmap]

lemma finite_Cl (he : e.Nice) (w : List ℕ) : Finite (Cl e w) := by
  have : {v | v ∈ e.D ∧ e.E w v}.Finite := (finite_D_len e w.length).subset
    fun v (hv : v ∈ {v | v ∈ e.D ∧ e.E w v}) => ⟨hv.1, (he.2 _ _ hv.2).symm⟩
  exact this.to_subtype

lemma card_Cl_pos (he : e.Nice) {w : List ℕ} (hw : w ∈ e.D) : 1 ≤ Nat.card (Cl e w) := by
  have := finite_Cl he w
  have : Nonempty (Cl e w) := ⟨⟨w, hw, he.1.2.1 w hw⟩⟩
  have := Finite.card_pos (α := Cl e w)
  omega

/-- points of a star other than its centre -/
lemma star_point {w : List ℕ} (hw : w ∈ e.D) {q : X he} (hq : q ∈ starK he (cr e w)) :
    ∃ v ∈ e.D, e.E w v ∧ ∃ s ∈ Icc (0 : ℝ) 1, q.1 = P e v s := by
  obtain ⟨v, hv, hc, s, hs, h⟩ := (mem_starK he).1 hq
  exact ⟨v, hv, E_of_cr he hw hv hc.symm, s, hs, h⟩

theorem cut_star_lower {w : List ℕ} (hw : w ∈ e.D) :
    Cut (starK he (cr e w)) (Nat.card (Cl e w × Bool)) := by
  have := finite_Cl he w
  let z := γ he hw (1 / 2)
  have hz : z ∈ starK he (cr e w) := γ_mem he hw ⟨by norm_num, by norm_num⟩
  -- points of the star minus the centre
  have hpt : ∀ q ∈ starK he (cr e w) \ {z}, ∃ v ∈ e.D, e.E w v ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      s ≠ 1 / 2 ∧ q.1 = P e v s := by
    rintro q ⟨hq, hqz⟩
    obtain ⟨v, hv, hE, s, hs, h⟩ := star_point he hw hq
    refine ⟨v, hv, hE, s, hs, fun hs' => hqz (Subtype.ext ?_), h⟩
    rw [h, γ_val he hw ⟨by norm_num, by norm_num⟩, hs']
    exact P_eq.2 ⟨(cr_eq he hE).symm, Or.inr ⟨rfl, rfl⟩⟩
  let U : Cl e w × Bool → Set (X he) := fun i =>
    if i.2 then {q | 0 < (q.1 i.1.1).2} else {q | (q.1 i.1.1).2 < 0}
  apply cut_of_index hz U
  · rintro ⟨v, b⟩
    cases b
    · exact isOpen_lt (continuous_coord2 he _) continuous_const
    · exact isOpen_lt continuous_const (continuous_coord2 he _)
  · rintro ⟨⟨v, hv, hE⟩, b⟩
    have key : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 → γ he hv s ∈ starK he (cr e w) \ {z} := by
      intro s hs hs2
      refine ⟨by rw [cr_eq he hE]; exact γ_mem he hv hs, fun h => hs2 ?_⟩
      have := congrArg Subtype.val (show γ he hv s = z from h)
      rw [γ_val he hv hs, γ_val he hw ⟨by norm_num, by norm_num⟩, P_eq] at this
      rcases this.2 with ⟨-, h'⟩ | ⟨h', -⟩ <;> exact h'
    cases b
    · refine ⟨γ he hv 0, key 0 ⟨le_rfl, zero_le_one⟩ (by norm_num), ?_⟩
      show ((γ he hv 0).1 v).2 < 0
      rw [γ_val he hv ⟨le_rfl, zero_le_one⟩, P_snd, if_pos rfl]; norm_num
    · refine ⟨γ he hv 1, key 1 ⟨zero_le_one, le_rfl⟩ (by norm_num), ?_⟩
      show 0 < ((γ he hv 1).1 v).2
      rw [γ_val he hv ⟨zero_le_one, le_rfl⟩, P_snd, if_pos rfl]; norm_num
  · rintro ⟨⟨v1, hv1, hE1⟩, b1⟩ ⟨⟨v2, hv2, hE2⟩, b2⟩ q hq h1 h2
    obtain ⟨v, hv, hE, s, hs, hs2, hqv⟩ := hpt q hq
    have hval : ∀ u, (q.1 u).2 = if v = u then s - 1 / 2 else 0 := fun u => by rw [hqv, P_snd]
    have h1' : if b1 then 0 < (q.1 v1).2 else (q.1 v1).2 < 0 := by cases b1 <;> exact h1
    have h2' : if b2 then 0 < (q.1 v2).2 else (q.1 v2).2 < 0 := by cases b2 <;> exact h2
    rw [hval] at h1' h2'
    have e1 : v = v1 := by
      by_contra hc; rw [if_neg hc] at h1'; cases b1 <;> simp at h1'
    have e2 : v = v2 := by
      by_contra hc; rw [if_neg hc] at h2'; cases b2 <;> simp at h2'
    subst e1; subst e2
    rw [if_pos rfl] at h1' h2'
    cases b1 <;> cases b2 <;> simp at h1' h2' ⊢ <;> linarith
  · intro q hq
    obtain ⟨v, hv, hE, s, hs, hs2, hqv⟩ := hpt q hq
    have hval : (q.1 v).2 = s - 1 / 2 := by rw [hqv, P_snd, if_pos rfl]
    by_cases h : 1 / 2 < s
    · refine ⟨(⟨v, hv, hE⟩, true), ?_⟩
      show 0 < (q.1 v).2
      rw [hval]; linarith
    · refine ⟨(⟨v, hv, hE⟩, false), ?_⟩
      show (q.1 v).2 < 0
      have := lt_of_le_of_ne (not_lt.1 h) hs2
      rw [hval]; linarith

/-- splitting `[0,1] \ {t}` into a far part and a part containing 1/2 -/
lemma split_interval {t : ℝ} (ht0 : t ∈ Icc (0 : ℝ) 1) (ht : t ≠ 1 / 2) :
    ∃ Far Mid : Set ℝ, IsPreconnected Far ∧ IsPreconnected Mid ∧ Far ⊆ Icc 0 1 ∧
      Mid ⊆ Icc 0 1 ∧ (1 / 2 : ℝ) ∈ Mid ∧ t ∉ Far ∧ t ∉ Mid ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ≠ t → s ∈ Far ∨ s ∈ Mid := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine ⟨Ico 0 t, Ioc t 1, isPreconnected_Ico, isPreconnected_Ioc, (fun s hs => ⟨hs.1, by linarith [hs.2, ht0.2]⟩),
      fun s hs => ⟨by linarith [hs.1, ht0.1], hs.2⟩,
      ⟨h, by norm_num⟩, fun h' => lt_irrefl _ h'.2, fun h' => lt_irrefl _ h'.1, ?_⟩
    rintro s ⟨hs0, hs1⟩ hst
    rcases lt_or_gt_of_ne hst with h' | h'
    · exact Or.inl ⟨hs0, h'⟩
    · exact Or.inr ⟨h', hs1⟩
  · refine ⟨Ioc t 1, Ico 0 t, isPreconnected_Ioc, isPreconnected_Ico, ?_, (fun s hs => ⟨hs.1, by linarith [hs.2, ht0.2]⟩),
      ⟨by norm_num, h⟩, fun h' => lt_irrefl _ h'.1, fun h' => lt_irrefl _ h'.2, ?_⟩
    · intro s ⟨hs0, hs1⟩; exact ⟨by linarith, hs1⟩
    rintro s ⟨hs0, hs1⟩ hst
    rcases lt_or_gt_of_ne hst with h' | h'
    · exact Or.inr ⟨hs0, h'⟩
    · exact Or.inl ⟨h', hs1⟩

theorem cut_star_upper {w : List ℕ} (hw : w ∈ e.D) {N : ℕ} (hc : Cut (starK he (cr e w)) N) :
    N ≤ Nat.card (Cl e w × Bool) := by
  have := finite_Cl he w
  apply cut_le _ hc
  intro p hp
  obtain ⟨v, hv, hEv, t, ht, hpv⟩ := star_point he hw hp
  have hcrv : cr e v = cr e w := (cr_eq he hEv).symm
  by_cases ht2 : t = 1 / 2
  · -- p is the centre: 2|C| arms
    refine ⟨Cl e w × Bool, inferInstance, fun i =>
      if i.2 then γ he i.1.2.1 '' Ioc (1 / 2) 1 else γ he i.1.2.1 '' Ico 0 (1 / 2), le_rfl,
      fun i => ?_, fun i => ?_, fun q hq => ?_⟩
    · dsimp only
      split_ifs
      · exact isPreconnected_Ioc.image _ (continuous_γ he _).continuousOn
      · exact isPreconnected_Ico.image _ (continuous_γ he _).continuousOn
    · obtain ⟨⟨u, hu, hEu⟩, b⟩ := i
      have hcru : cr e u = cr e w := (cr_eq he hEu).symm
      rintro r hr
      have : ∃ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 ∧ r = γ he hu s := by
        dsimp only at hr
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hr
        · obtain ⟨s, hs, rfl⟩ := hr
          exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, ne_of_lt hs.2, rfl⟩
        · obtain ⟨s, hs, rfl⟩ := hr
          exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, ne_of_gt hs.1, rfl⟩
      obtain ⟨s, hs, hs2, rfl⟩ := this
      refine ⟨hcru ▸ γ_mem he hu hs, fun h => hs2 ?_⟩
      have := congrArg Subtype.val (show γ he hu s = p from h)
      rw [γ_val he hu hs, hpv, P_eq, ht2] at this
      rcases this.2 with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h
    · obtain ⟨⟨u, hu, hEu, s, hs, hq'⟩, hqp⟩ := And.intro (star_point he hw hq.1) hq.2
      have hs2 : s ≠ 1 / 2 := by
        intro h; apply hqp
        apply Subtype.ext
        rw [hq', hpv, h, ht2]
        exact P_eq.2 ⟨(cr_eq he hEu).symm.trans hcrv.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hqg : q = γ he hu s := Subtype.ext (by rw [γ_val he hu hs, hq'])
      refine mem_iUnion.2 ⟨(⟨u, hu, hEu⟩, decide (1 / 2 < s)), ?_⟩
      by_cases h : 1 / 2 < s
      · simp only [h, decide_true, if_true]; exact ⟨s, ⟨h, hs.2⟩, hqg.symm⟩
      · simp only [h, decide_false, Bool.false_eq_true, if_false]
        exact ⟨s, ⟨hs.1, lt_of_le_of_ne (not_lt.1 h) hs2⟩, hqg.symm⟩
  · -- p is not the centre: 2 pieces
    obtain ⟨Far, Mid, hF, hM, hFs, hMs, hhalf, htF, htM, hcov⟩ := split_interval ht ht2
    let Kt : Option {u // u ∈ e.D ∧ cr e u = cr e w ∧ u ≠ v} → Set (X he) := fun o =>
      o.elim (γ he hv '' Mid) fun u => γ he u.2.1 '' Icc 0 1
    refine ⟨Bool, inferInstance, fun b => if b then ⋃ o, Kt o else γ he hv '' Far, ?_,
      fun b => ?_, fun b => ?_, fun q hq => ?_⟩
    · have h1 := card_Cl_pos he hw
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      omega
    · cases b
      · exact hF.image _ (continuous_γ he _).continuousOn
      · simp only [if_true]
        apply isPreconnected_iUnion
        · refine ⟨γ he hv (1 / 2), mem_iInter.2 fun o => ?_⟩
          cases o with
          | none => exact ⟨1 / 2, hhalf, rfl⟩
          | some u => exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, γ_half he u.2.1 hv
              (u.2.2.1.trans hcrv.symm)⟩
        · intro o
          cases o with
          | none => exact hM.image _ (continuous_γ he _).continuousOn
          | some u => exact isPreconnected_Icc.image _ (continuous_γ he _).continuousOn
    · intro r hr
      have key : ∀ (u : List ℕ) (hu : u ∈ e.D), cr e u = cr e w → ∀ s ∈ Icc (0 : ℝ) 1,
          (u = v → s ≠ t) → γ he hu s ∈ starK he (cr e w) \ {p} := by
        intro u hu hcu s hs hst
        refine ⟨hcu ▸ γ_mem he hu hs, fun h => ?_⟩
        have := congrArg Subtype.val (show γ he hu s = p from h)
        rw [γ_val he hu hs, hpv, P_eq] at this
        rcases this.2 with ⟨h1, h2⟩ | ⟨-, h2⟩
        · exact hst h1 h2
        · exact ht2 h2
      cases b
      · simp only [Bool.false_eq_true, if_false] at hr
        obtain ⟨s, hs, rfl⟩ := hr
        exact key v hv hcrv s (hFs hs) fun _ h => htF (h ▸ hs)
      · simp only [if_true, mem_iUnion] at hr
        obtain ⟨o, hro⟩ := hr
        cases o with
        | none =>
          obtain ⟨s, hs, rfl⟩ := hro
          exact key v hv hcrv s (hMs hs) fun _ h => htM (h ▸ hs)
        | some u =>
          obtain ⟨s, hs, rfl⟩ := hro
          exact key u.1 u.2.1 u.2.2.1 s hs fun h => absurd h u.2.2.2
    · obtain ⟨u, hu, hEu, s, hs, hq'⟩ := star_point he hw hq.1
      have hqg : q = γ he hu s := Subtype.ext (by rw [γ_val he hu hs, hq'])
      by_cases huv : u = v
      · subst huv
        have hst : s ≠ t := by
          intro h; apply hq.2; apply Subtype.ext; rw [hq', hpv, h]
        rcases hcov s hs hst with h | h
        · exact mem_iUnion.2 ⟨false, by simp only [Bool.false_eq_true, if_false]; exact ⟨s, h, hqg.symm⟩⟩
        · refine mem_iUnion.2 ⟨true, ?_⟩
          simp only [if_true]
          exact mem_iUnion.2 ⟨none, ⟨s, h, hqg.symm⟩⟩
      · refine mem_iUnion.2 ⟨true, ?_⟩
        simp only [if_true]
        exact mem_iUnion.2 ⟨some ⟨u, hu, (cr_eq he hEu).symm, huv⟩, ⟨s, hs, hqg.symm⟩⟩

end Star
end SoficSofic
