/- The star space: closedness, the "geometric" map Φ to `T = List ℕ → ℝ × ℝ`,
   validity of the compact automatic space, and `A_E ≅ Φ(Y)`. -/
import SoficSofic.Reals

namespace SoficSofic
namespace Star

open Topology Set

set_option linter.deprecated false

/-! ### Basic facts on `glue w x = (w + 4) # x` -/

lemma glue_lt (w : List ℕ) (x : ℕ → ℕ) {i : ℕ} (h : i < w.length) : glue w x i = w[i] + 4 := by
  unfold glue; rw [prepend_lt (by simp; omega), List.getElem_append_left (by simpa using h)]; simp

lemma glue_len (w : List ℕ) (x : ℕ → ℕ) : glue w x w.length = 2 := by
  unfold glue; rw [prepend_lt (by simp)]; simp

lemma glue_prefix (w : List ℕ) (x x' : ℕ → ℕ) {i : ℕ} (h : i < w.length + 1) :
    glue w x i = glue w x' i := by
  rcases Nat.lt_or_ge i w.length with h' | h'
  · rw [glue_lt w x h', glue_lt w x' h']
  · have : i = w.length := by omega
    subst this; rw [glue_len, glue_len]

lemma glue_tail (w : List ℕ) (x : ℕ → ℕ) (j : ℕ) : glue w x (w.length + 1 + j) = x j := by
  unfold glue
  rw [prepend_ge (by simp only [List.length_append, List.length_map, List.length_singleton]; omega)]
  congr 1
  simp only [List.length_append, List.length_map, List.length_singleton]; omega

lemma glue_ne2 (w : List ℕ) (x : ℕ → ℕ) {i : ℕ} (h : i < w.length) : glue w x i ≠ 2 := by
  rw [glue_lt w x h]; omega

lemma glue_first2 {w : List ℕ} {x : ℕ → ℕ} {n : ℕ} (h2 : glue w x n = 2)
    (hlt : ∀ i < n, glue w x i ≠ 2) : w.length = n := by
  rcases Nat.lt_trichotomy w.length n with h | h | h
  · exact absurd (glue_len w x) (hlt _ h)
  · exact h
  · exact absurd h2 (glue_ne2 w x h)

lemma glue_inj {w w' : List ℕ} {x x' : ℕ → ℕ} (h : glue w x = glue w' x') : w = w' ∧ x = x' := by
  have hl : w'.length = w.length := by
    apply glue_first2 (x := x')
    · rw [← h]; exact glue_len w x
    · intro i hi; rw [← h]; exact glue_ne2 w x hi
  have hw : w = w' := by
    apply List.ext_getElem hl.symm
    intro i h1 h2
    have := congrFun h i
    rw [glue_lt w x h1, glue_lt w' x' h2] at this
    omega
  subst hw
  exact ⟨rfl, funext fun j => by have := congrFun h (w.length + 1 + j); rwa [glue_tail, glue_tail] at this⟩

lemma infL_ne2 {e : AESCode} {a : ℕ} (h : a ∈ infL e) : a ≠ 2 := by
  simp only [infL, sig, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨t, -, rfl⟩ <;> omega

lemma InfS_not_glue {e : AESCode} {y : ℕ → ℕ} (h : InfS e y) (w : List ℕ) (x : ℕ → ℕ) :
    y ≠ glue w x := by
  rintro rfl; exact infL_ne2 (h w.length) (glue_len w x)

lemma D_letters {e : AESCode} {w : List ℕ} (hw : w ∈ e.D) {i : ℕ} (hi : i < w.length) :
    w[i] + 4 ∈ sig e := by
  obtain ⟨ρ, -, hρ, -⟩ := hw
  exact List.mem_map.2 ⟨_, hρ i hi, rfl⟩

lemma sig_infL {e : AESCode} {a : ℕ} (h : a ∈ sig e) : a ∈ infL e := List.mem_cons_of_mem _ h

lemma bin_mem {x : ℕ → ℕ} (hx : Bin x) (i : ℕ) : x i = 0 ∨ x i = 1 := bin_iff.1 hx i

/-! ### Cylinders -/

def cyl (y : ℕ → ℕ) (N : ℕ) : Set (ℕ → ℕ) := {z | ∀ i < N, z i = y i}

lemma cyl_open (y : ℕ → ℕ) (N : ℕ) : IsOpen (cyl y N) := by
  have : cyl y N = ⋂ i ∈ Finset.range N, (fun z : ℕ → ℕ => z i) ⁻¹' {y i} := by
    ext z; simp [cyl]
  rw [this]
  exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)

lemma cyl_nhds (y : ℕ → ℕ) (N : ℕ) : cyl y N ∈ 𝓝 y :=
  (cyl_open y N).mem_nhds fun _ _ => rfl

/-! ### The carrier `Y` is closed -/

theorem carrier_closed (e : AESCode) : IsClosed (star e).carrier := by
  apply isClosed_of_closure_subset
  intro y hy
  have probe : ∀ N, ∃ z ∈ (star e).carrier, ∀ i < N, z i = y i := by
    intro N
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hy _ (cyl_nhds y N)
    exact ⟨z, hz2, hz1⟩
  rw [mem_carrier]
  by_cases hinf : InfS e y
  · exact Or.inr hinf
  left
  have hex : ∃ i, y i ∉ infL e := by
    by_contra hc; push Not at hc; exact hinf hc
  classical
  let i₀ := Nat.find hex
  have hi₀ : y i₀ ∉ infL e := Nat.find_spec hex
  have hlt : ∀ i < i₀, y i ∈ infL e := fun i hi => by
    have := Nat.find_min hex hi; push Not at this; exact this
  -- any probe agreeing on [0, i₀] is `glue w _` with `|w| = i₀`
  have key : ∀ N, i₀ < N → ∃ w x, w ∈ e.D ∧ Bin x ∧ w.length = i₀ ∧
      ∀ i < N, glue w x i = y i := by
    intro N hN
    obtain ⟨z, hz, hzy⟩ := probe N
    rcases (mem_carrier e z).1 hz with ⟨w, hw, x, hx, rfl⟩ | hzi
    · refine ⟨w, x, hw, hx, ?_, hzy⟩
      rcases Nat.lt_trichotomy w.length i₀ with h | h | h
      · exfalso
        have := hzy w.length (by omega)
        rw [glue_len] at this
        exact infL_ne2 (hlt _ h) this.symm
      · exact h
      · exfalso
        have := hzy i₀ hN
        rw [glue_lt w x h] at this
        exact hi₀ (this ▸ sig_infL (D_letters hw h))
    · exact absurd (hzy i₀ hN ▸ hzi i₀) hi₀
  obtain ⟨w, x, hw, hx, hlen, hagree⟩ := key (i₀ + 1) (by omega)
  refine ⟨w, hw, fun j => y (i₀ + 1 + j), ?_, ?_⟩
  · intro j
    obtain ⟨w', x', -, hx', hlen', hagree'⟩ := key (i₀ + 2 + j) (by omega)
    have := hagree' (i₀ + 1 + j) (by omega)
    rw [← hlen', glue_tail] at this
    show y (i₀ + 1 + j) ∈ [0, 1]
    rw [← hlen', ← this]
    exact hx' j
  · funext i
    rcases Nat.lt_or_ge i (i₀ + 1) with h | h
    · rw [glue_prefix w _ x (by omega)]; exact (hagree i h).symm
    · obtain ⟨j, rfl⟩ : ∃ j, i = i₀ + 1 + j := ⟨i - i₀ - 1, by omega⟩
      rw [← hlen, glue_tail]

/-! ### The map Φ -/

/-- The target space: functions `List ℕ → ℝ × ℝ` with the product topology (Hausdorff). -/
abbrev T := List ℕ → ℝ × ℝ

/-- The point at parameter `t` on the arc of `w`: coordinate `κ w` carries the class marker,
coordinate `λ w` carries `t - 1/2`. -/
noncomputable def Pt (κ lam : List ℕ → List ℕ) (w : List ℕ) (t : ℝ) : T :=
  fun u => (if κ w = u then 1 else 0, if lam w = u then t - 1 / 2 else 0)

open Classical in
noncomputable def Φ (κ lam : List ℕ → List ℕ) (y : ℕ → ℕ) : T :=
  if h : ∃ w x, y = glue w x then Pt κ lam h.choose (rr h.choose_spec.choose) else 0

lemma Φ_glue (κ lam : List ℕ → List ℕ) (w : List ℕ) (x : ℕ → ℕ) :
    Φ κ lam (glue w x) = Pt κ lam w (rr x) := by
  have h : ∃ w' x', glue w x = glue w' x' := ⟨w, x, rfl⟩
  unfold Φ; rw [dif_pos h]
  obtain ⟨e1, e2⟩ := glue_inj h.choose_spec.choose_spec
  exact (congrArg₂ (fun a b => Pt κ lam a (rr b)) e1 e2).symm

lemma Φ_inf {e : AESCode} (κ lam : List ℕ → List ℕ) {y : ℕ → ℕ} (hy : InfS e y) :
    Φ κ lam y = 0 := by
  unfold Φ
  rw [dif_neg]
  rintro ⟨w, x, rfl⟩
  exact InfS_not_glue hy w x rfl

lemma Pt_ne_zero (κ lam : List ℕ → List ℕ) (w : List ℕ) (t : ℝ) : Pt κ lam w t ≠ 0 := by
  intro h
  have := congrArg (fun p => (p (κ w)).1) h
  simp [Pt] at this

lemma Pt_eq_iff {κ lam : List ℕ → List ℕ} {w w' : List ℕ} {t t' : ℝ}
    (hlam : lam w = lam w' → w = w') :
    Pt κ lam w t = Pt κ lam w' t' ↔ κ w = κ w' ∧ ((w = w' ∧ t = t') ∨ (t = 1 / 2 ∧ t' = 1 / 2)) := by
  constructor
  · intro h
    have hk : κ w = κ w' := by
      by_contra hc
      have h1 := congrArg (fun p => (p (κ w)).1) h
      simp [Pt, Ne.symm hc] at h1
    refine ⟨hk, ?_⟩
    by_cases hl : lam w' = lam w
    · have := hlam hl.symm; subst this
      left
      have h2 := congrArg (fun p => (p (lam w)).2) h
      simp [Pt] at h2
      exact ⟨rfl, by linarith⟩
    · right
      have h2 := congrArg (fun p => (p (lam w)).2) h
      have h3 := congrArg (fun p => (p (lam w')).2) h
      simp [Pt, hl, Ne.symm hl] at h2 h3
      constructor <;> linarith
  · rintro ⟨hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · funext u; simp [Pt, hk]

lemma continuous_Pt (κ lam : List ℕ → List ℕ) (w : List ℕ) : Continuous (Pt κ lam w) := by
  apply continuous_pi; intro u
  simp only [Pt]
  apply Continuous.prodMk continuous_const
  split_ifs
  · exact continuous_id.sub continuous_const
  · exact continuous_const

/-- The shifted tail `z ↦ (z_{n+j})_j` is continuous. -/
lemma continuous_tailFrom (n : ℕ) : Continuous fun z : ℕ → ℕ => fun j => z (n + j) :=
  continuous_pi fun j => continuous_apply (n + j)

/-- Continuity of Φ on `Y`, under a "bounded fibres" condition on the labels. -/
theorem Φ_continuousOn (e : AESCode) (κ lam : List ℕ → List ℕ)
    (hfib : ∀ u, ∃ N, ∀ w ∈ e.D, (κ w = u ∨ lam w = u) → w.length < N) :
    ContinuousOn (Φ κ lam) (star e).carrier := by
  apply continuousOn_pi.2
  intro u y hy
  rcases (mem_carrier e y).1 hy with ⟨w, hw, x, hx, rfl⟩ | hyi
  · -- near a point of an arc
    let g : (ℕ → ℕ) → ℝ × ℝ := fun z =>
      (if κ w = u then 1 else 0, if lam w = u then rr (fun j => z (w.length + 1 + j)) - 1 / 2 else 0)
    have hg : Continuous g := by
      apply Continuous.prodMk continuous_const
      split_ifs
      · exact (continuous_rr.comp (continuous_tailFrom _)).sub continuous_const
      · exact continuous_const
    have hloc : ∀ z ∈ cyl (glue w x) (w.length + 1), z ∈ (star e).carrier →
        Φ κ lam z u = g z := by
      intro z hz hzc
      rcases (mem_carrier e z).1 hzc with ⟨w', hw', x', hx', rfl⟩ | hzi
      · have hl : w'.length = w.length := by
          apply glue_first2 (x := x')
          · rw [hz _ (by omega), glue_len]
          · intro i hi; rw [hz i (by omega)]; exact glue_ne2 w x hi
        have hww : w' = w := by
          apply List.ext_getElem hl
          intro i h1 h2
          have := hz i (by omega)
          rw [glue_lt w' x' h1, glue_lt w x h2] at this; omega
        subst hww
        rw [Φ_glue]
        simp only [g, Pt, glue_tail]
      · exfalso
        have := hz w.length (by omega)
        rw [glue_len] at this
        exact infL_ne2 (hzi _) this
    have heq : Φ κ lam (glue w x) u = g (glue w x) :=
      hloc _ (fun _ _ => rfl) hy
    exact (hg.continuousAt.continuousWithinAt).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.2 (Filter.mem_of_superset (cyl_nhds _ _) fun z hz hzc =>
        hloc z hz hzc)) heq
  · -- near the point at infinity
    obtain ⟨N, hN⟩ := hfib u
    have hloc : ∀ z ∈ cyl y N, z ∈ (star e).carrier → Φ κ lam z u = (0, 0) := by
      intro z hz hzc
      rcases (mem_carrier e z).1 hzc with ⟨w', hw', x', hx', rfl⟩ | hzi
      · rw [Φ_glue]
        have hl : N ≤ w'.length := by
          by_contra hc; push Not at hc
          have := hz w'.length hc
          rw [glue_len] at this
          exact infL_ne2 (hyi _) this.symm
        have h1 : κ w' ≠ u := fun h => by have := hN w' hw' (Or.inl h); omega
        have h2 : lam w' ≠ u := fun h => by have := hN w' hw' (Or.inr h); omega
        simp [Pt, h1, h2]
      · rw [Φ_inf κ lam hzi]; rfl
    have heq : Φ κ lam y u = (0, 0) := hloc y (fun _ _ => rfl) hy
    exact (continuous_const.continuousAt.continuousWithinAt).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.2 (Filter.mem_of_superset (cyl_nhds _ _) fun z hz hzc =>
        hloc z hz hzc)) heq

/-! ### Class representatives -/

noncomputable def cr (e : AESCode) (w : List ℕ) : List ℕ := Classical.epsilon fun v => e.E w v

variable {e : AESCode}

lemma cr_spec (he : e.Nice) {w : List ℕ} (hw : w ∈ e.D) : e.E w (cr e w) :=
  Classical.epsilon_spec (p := fun v => e.E w v) ⟨w, he.1.2.1 w hw⟩

lemma cr_eq (he : e.Nice) {w w' : List ℕ} (h : e.E w w') : cr e w = cr e w' := by
  unfold cr
  congr 1
  funext v
  apply propext
  exact ⟨fun h' => he.1.2.2.2 _ _ _ (he.1.2.2.1 _ _ h) h', fun h' => he.1.2.2.2 _ _ _ h h'⟩

lemma E_of_cr (he : e.Nice) {w w' : List ℕ} (hw : w ∈ e.D) (hw' : w' ∈ e.D)
    (h : cr e w = cr e w') : e.E w w' :=
  he.1.2.2.2 _ _ _ (cr_spec he hw) (he.1.2.2.1 _ _ (h ▸ cr_spec he hw'))

lemma cr_iff (he : e.Nice) {w w' : List ℕ} (hw : w ∈ e.D) (hw' : w' ∈ e.D) :
    cr e w = cr e w' ↔ e.E w w' := ⟨E_of_cr he hw hw', cr_eq he⟩

lemma cr_len (he : e.Nice) {w : List ℕ} (hw : w ∈ e.D) : (cr e w).length = w.length :=
  (he.2 _ _ (cr_spec he hw)).symm

/-- the geometric map of `A_E` -/
noncomputable def ΦE (e : AESCode) : (ℕ → ℕ) → T := Φ (cr e) id

lemma fib_cr (he : e.Nice) : ∀ u, ∃ N, ∀ w ∈ e.D, (cr e w = u ∨ id w = u) → w.length < N := by
  intro u
  refine ⟨u.length + 1, fun w hw h => ?_⟩
  rcases h with h | h
  · rw [← h, cr_len he hw]; omega
  · rw [← h]; simp

theorem rel_iff_Φ (he : e.Nice) (y y' : ℕ → ℕ) :
    (star e).rel y y' ↔ y ∈ (star e).carrier ∧ y' ∈ (star e).carrier ∧ ΦE e y = ΦE e y' := by
  rw [rel_iff]
  constructor
  · rintro (⟨rfl, hy⟩ | ⟨w, hw, x, x', hr, rfl, rfl⟩ | ⟨w, w', hl, hE, x, x', hr, rfl, rfl⟩ |
      ⟨hy, hy'⟩)
    · exact ⟨hy, hy, rfl⟩
    · obtain ⟨b, b', hrr⟩ := reqRel_iff_rr.1 hr
      refine ⟨(mem_carrier e _).2 (Or.inl ⟨w, hw, x, b, rfl⟩),
        (mem_carrier e _).2 (Or.inl ⟨w, hw, x', b', rfl⟩), ?_⟩
      simp only [ΦE, Φ_glue, hrr]
    · obtain ⟨b, b', h1, h2⟩ := halfRel_iff_rr.1 hr
      have hw := (he.1.1 _ _ hE).1
      have hw' := (he.1.1 _ _ hE).2
      refine ⟨(mem_carrier e _).2 (Or.inl ⟨w, hw, x, b, rfl⟩),
        (mem_carrier e _).2 (Or.inl ⟨w', hw', x', b', rfl⟩), ?_⟩
      simp only [ΦE, Φ_glue]
      exact (Pt_eq_iff id).2 ⟨cr_eq he hE, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨(mem_carrier e _).2 (Or.inr hy), (mem_carrier e _).2 (Or.inr hy'),
        by simp only [ΦE, Φ_inf _ _ hy, Φ_inf _ _ hy']⟩
  · rintro ⟨hy, hy', hΦ⟩
    rcases (mem_carrier e y).1 hy with ⟨w, hw, x, hx, rfl⟩ | hyi <;>
      rcases (mem_carrier e y').1 hy' with ⟨w', hw', x', hx', rfl⟩ | hyi'
    · simp only [ΦE, Φ_glue] at hΦ
      obtain ⟨hk, ⟨rfl, ht⟩ | ⟨h1, h2⟩⟩ := (Pt_eq_iff id).1 hΦ
      · exact Or.inr (Or.inl ⟨w, hw, x, x', reqRel_iff_rr.2 ⟨hx, hx', ht⟩, rfl, rfl⟩)
      · have hE := E_of_cr he hw hw' hk
        exact Or.inr (Or.inr (Or.inl ⟨w, w', he.2 _ _ hE, hE, x, x',
          halfRel_iff_rr.2 ⟨hx, hx', h1, h2⟩, rfl, rfl⟩))
    · simp only [ΦE, Φ_glue, Φ_inf _ _ hyi'] at hΦ
      exact absurd hΦ (Pt_ne_zero _ _ _ _)
    · simp only [ΦE, Φ_glue, Φ_inf _ _ hyi] at hΦ
      exact absurd hΦ.symm (Pt_ne_zero _ _ _ _)
    · exact Or.inr (Or.inr (Or.inr ⟨hyi, hyi'⟩))

theorem ΦE_continuousOn (he : e.Nice) : ContinuousOn (ΦE e) (star e).carrier :=
  Φ_continuousOn e _ _ (fib_cr he)

/-! ### Validity -/

theorem star_valid (he : e.Nice) : (star e).Valid := by
  refine ⟨carrier_closed e, ?_, fun y y' h => ?_, fun y hy => ?_, fun y y' h => ?_,
    fun y y' y'' h h' => ?_⟩
  · have hs : IsClosed ((star e).carrier ×ˢ (star e).carrier) :=
      (carrier_closed e).prod (carrier_closed e)
    have hc : ContinuousOn (fun p : (ℕ → ℕ) × (ℕ → ℕ) => (ΦE e p.1, ΦE e p.2))
        ((star e).carrier ×ˢ (star e).carrier) :=
      ((ΦE_continuousOn he).comp continuousOn_fst
          fun p (hp : p ∈ (star e).carrier ×ˢ (star e).carrier) => hp.1).prodMk
        ((ΦE_continuousOn he).comp continuousOn_snd
          fun p (hp : p ∈ (star e).carrier ×ˢ (star e).carrier) => hp.2)
    have := hc.preimage_isClosed_of_isClosed hs isClosed_diagonal
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_inter_iff, mem_prod, mem_preimage, mem_diagonal_iff,
      rel_iff_Φ he, and_assoc]
  · exact ⟨((rel_iff_Φ he _ _).1 h).1, ((rel_iff_Φ he _ _).1 h).2.1⟩
  · exact (rel_iff_Φ he _ _).2 ⟨hy, hy, rfl⟩
  · obtain ⟨a, b, c⟩ := (rel_iff_Φ he _ _).1 h
    exact (rel_iff_Φ he _ _).2 ⟨b, a, c.symm⟩
  · obtain ⟨a, b, c⟩ := (rel_iff_Φ he _ _).1 h
    obtain ⟨-, b', c'⟩ := (rel_iff_Φ he _ _).1 h'
    exact (rel_iff_Φ he _ _).2 ⟨a, b', c.trans c'⟩

/-! ### Compactness -/

theorem carrier_compact (e : AESCode) : IsCompact (star e).carrier := by
  let S : Set ℕ := {0, 1, 2} ∪ {a | a ∈ infL e}
  have hS : S.Finite := (Set.toFinite _).union (infL e).finite_toSet
  have hsub : (star e).carrier ⊆ Set.pi univ fun _ => S := by
    intro y hy i _
    rcases (mem_carrier e y).1 hy with ⟨w, hw, x, hx, rfl⟩ | hyi
    · rcases Nat.lt_trichotomy i w.length with h | rfl | h
      · rw [glue_lt w x h]; exact Or.inr (sig_infL (D_letters hw h))
      · rw [glue_len]; simp [S]
      · obtain ⟨j, rfl⟩ : ∃ j, i = w.length + 1 + j := ⟨i - w.length - 1, by omega⟩
        rw [glue_tail]; rcases bin_mem hx j with h | h <;> simp [S, h]
    · exact Or.inr (hyi i)
  exact (isCompact_univ_pi fun _ => hS.isCompact).of_isClosed_subset (carrier_closed e) hsub

instance (e : AESCode) : CompactSpace (star e).carrier :=
  isCompact_iff_compactSpace.1 (carrier_compact e)

/-! ### A general embedding `A_E → T` -/

/-- Φ for labels `κ, λ` inducing the same identifications as `ΦE`. -/
structure GoodLabels (e : AESCode) (κ lam : List ℕ → List ℕ) : Prop where
  fib : ∀ u, ∃ N, ∀ w ∈ e.D, (κ w = u ∨ lam w = u) → w.length < N
  kappa : ∀ w ∈ e.D, ∀ w' ∈ e.D, κ w = κ w' ↔ e.E w w'
  inj : ∀ w ∈ e.D, ∀ w' ∈ e.D, lam w = lam w' → w = w'

lemma goodLabels_cr (he : e.Nice) : GoodLabels e (cr e) id :=
  ⟨fib_cr he, fun _ hw _ hw' => cr_iff he hw hw', fun _ _ _ _ h => h⟩

lemma Φ_eq_iff {κ lam : List ℕ → List ℕ} (he : e.Nice) (hg : GoodLabels e κ lam) {y y' : ℕ → ℕ}
    (hy : y ∈ (star e).carrier) (hy' : y' ∈ (star e).carrier) :
    Φ κ lam y = Φ κ lam y' ↔ ΦE e y = ΦE e y' := by
  rcases (mem_carrier e y).1 hy with ⟨w, hw, x, hx, rfl⟩ | hyi <;>
    rcases (mem_carrier e y').1 hy' with ⟨w', hw', x', hx', rfl⟩ | hyi'
  · simp only [ΦE, Φ_glue]
    rw [Pt_eq_iff (hg.inj w hw w' hw'), Pt_eq_iff id, hg.kappa w hw w' hw', cr_iff he hw hw']
  · simp only [ΦE, Φ_glue, Φ_inf _ _ hyi']
    exact ⟨fun h => absurd h (Pt_ne_zero _ _ _ _), fun h => absurd h (Pt_ne_zero _ _ _ _)⟩
  · simp only [ΦE, Φ_glue, Φ_inf _ _ hyi]
    exact ⟨fun h => absurd h.symm (Pt_ne_zero _ _ _ _), fun h => absurd h.symm (Pt_ne_zero _ _ _ _)⟩
  · simp only [ΦE, Φ_inf _ _ hyi, Φ_inf _ _ hyi']

/-- The induced map on the quotient `A_E`. -/
noncomputable def Φbar (he : e.Nice) {κ lam : List ℕ → List ℕ} (hg : GoodLabels e κ lam) :
    (star e).Space → T :=
  Quot.lift (fun y : (star e).carrier => Φ κ lam y.1) fun a b h =>
    (Φ_eq_iff he hg a.2 b.2).2 ((rel_iff_Φ he _ _).1 h).2.2

theorem Φbar_continuous (he : e.Nice) {κ lam : List ℕ → List ℕ} (hg : GoodLabels e κ lam) :
    Continuous (Φbar he hg) :=
  continuous_quot_lift _ (continuousOn_iff_continuous_restrict.1 (Φ_continuousOn e κ lam hg.fib))

theorem Φbar_injective (he : e.Nice) {κ lam : List ℕ → List ℕ} (hg : GoodLabels e κ lam) :
    Function.Injective (Φbar he hg) := by
  intro a b h
  induction a using Quot.ind with | mk a => ?_
  induction b using Quot.ind with | mk b => ?_
  apply Quot.sound
  exact (rel_iff_Φ he _ _).2 ⟨a.2, b.2, (Φ_eq_iff he hg a.2 b.2).1 h⟩

instance (e : AESCode) : CompactSpace (star e).Space := by
  unfold CASCode.Space; infer_instance

/-- `A_E` is homeomorphic to the image of Φ. -/
noncomputable def homeoRange (he : e.Nice) {κ lam : List ℕ → List ℕ} (hg : GoodLabels e κ lam) :
    (star e).Space ≃ₜ Set.range (Φbar he hg) :=
  ((Φbar_continuous he hg).isClosedEmbedding (Φbar_injective he hg)).isEmbedding.toHomeomorph

theorem range_Φbar (he : e.Nice) {κ lam : List ℕ → List ℕ} (hg : GoodLabels e κ lam) :
    Set.range (Φbar he hg) =
      {0} ∪ {p | ∃ w ∈ e.D, ∃ t ∈ Icc (0 : ℝ) 1, p = Pt κ lam w t} := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quot.ind with | mk a => ?_
    obtain ⟨y, hy⟩ := a
    show Φ κ lam y ∈ _
    rcases (mem_carrier e y).1 hy with ⟨w, hw, x, hx, rfl⟩ | hyi
    · exact Or.inr ⟨w, hw, rr x, rr_mem x, Φ_glue _ _ _ _⟩
    · exact Or.inl (Φ_inf _ _ hyi)
  · rintro (rfl | ⟨w, hw, t, ht, rfl⟩)
    · have hy : (fun _ => 3) ∈ (star e).carrier :=
        (mem_carrier e _).2 (Or.inr fun _ => List.mem_cons_self)
      exact ⟨Quot.mk _ ⟨_, hy⟩, Φ_inf (e := e) _ _ fun _ => List.mem_cons_self⟩
    · obtain ⟨x, hx, rfl⟩ := rr_surj ht
      have hy : glue w x ∈ (star e).carrier := (mem_carrier e _).2 (Or.inl ⟨w, hw, x, hx, rfl⟩)
      exact ⟨Quot.mk _ ⟨_, hy⟩, Φ_glue _ _ _ _⟩

end Star
end SoficSofic
