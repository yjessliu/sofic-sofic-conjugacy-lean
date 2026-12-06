/- Lemma 2: for Nice presentations, `A_E ≅ A_E'` iff `(D,E) ≅ (D',E')`. -/
import SoficSofic.Stars

namespace SoficSofic
namespace Star

open Topology Set

set_option linter.deprecated false

/-! ### (⇐) an isomorphism gives a homeomorphism -/

theorem homeo_of_iso {e e' : AESCode} (he : e.Nice) (he' : e'.Nice) (hiso : e.Iso e') :
    Nonempty ((star e).Space ≃ₜ (star e').Space) := by
  classical
  obtain ⟨f, hf⟩ := hiso
  let κ : List ℕ → List ℕ := fun w => if h : w ∈ e.D then cr e' (f ⟨w, h⟩).1 else []
  let lam : List ℕ → List ℕ := fun w => if h : w ∈ e.D then (f ⟨w, h⟩).1 else []
  have hκ : ∀ w (hw : w ∈ e.D), κ w = cr e' (f ⟨w, hw⟩).1 := fun w hw => by simp [κ, hw]
  have hlam : ∀ w (hw : w ∈ e.D), lam w = (f ⟨w, hw⟩).1 := fun w hw => by simp [lam, hw]
  have hg : GoodLabels e κ lam := by
    refine ⟨fun u => ?_, fun w hw w' hw' => ?_, fun w hw w' hw' h => ?_⟩
    · -- bounded fibres
      have hG : {v | v ∈ e'.D ∧ v.length = u.length}.Finite := finite_D_len e' u.length
      have hF : {w | ∃ hw : w ∈ e.D, (f ⟨w, hw⟩).1 ∈ {v | v ∈ e'.D ∧ v.length = u.length}}.Finite := by
        have := (hG.preimage (f := fun w : e.D => (f w).1)
          (fun a _ b _ h => f.injective (Subtype.ext h))).image (fun w : e.D => w.1)
        refine this.subset ?_
        rintro w ⟨hw, hmem⟩
        exact ⟨⟨w, hw⟩, hmem, rfl⟩
      obtain ⟨N, hN⟩ := (hF.image List.length).bddAbove
      refine ⟨N + 1, fun w hw h => ?_⟩
      have hfD := (f ⟨w, hw⟩).2
      have hlen : (f ⟨w, hw⟩).1.length = u.length := by
        rcases h with h | h
        · rw [hκ w hw] at h; rw [← h, cr_len he' hfD]
        · rw [hlam w hw] at h; rw [h]
      have := hN ⟨w, ⟨hw, hfD, hlen⟩, rfl⟩
      omega
    · rw [hκ w hw, hκ w' hw', cr_iff he' (f _).2 (f _).2]
      exact (hf ⟨w, hw⟩ ⟨w', hw'⟩).symm
    · rw [hlam w hw, hlam w' hw'] at h
      have := f.injective (Subtype.ext h)
      exact congrArg Subtype.val this
  have hrange : Set.range (Φbar he hg) = Set.range (Φbar he' (goodLabels_cr he')) := by
    rw [range_Φbar, range_Φbar]
    congr 1
    ext p
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨w, hw, t, ht, rfl⟩
      refine ⟨(f ⟨w, hw⟩).1, (f ⟨w, hw⟩).2, t, ht, ?_⟩
      funext u; simp only [Pt, hκ w hw, hlam w hw, id]
    · rintro ⟨v, hv, t, ht, rfl⟩
      refine ⟨(f.symm ⟨v, hv⟩).1, (f.symm ⟨v, hv⟩).2, t, ht, ?_⟩
      funext u
      simp only [Pt, hκ _ (f.symm ⟨v, hv⟩).2, hlam _ (f.symm ⟨v, hv⟩).2, id, Subtype.coe_eta,
        Equiv.apply_symm_apply]
  exact ⟨(homeoRange he hg).trans ((Homeomorph.setCongr hrange).trans
    (homeoRange he' (goodLabels_cr he')).symm)⟩

/-! ### (⇒) a homeomorphism gives an isomorphism -/

lemma homeo_comp {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) (x : A) :
    h '' connectedComponent x = connectedComponent (h x) := by
  simpa [connectedComponentIn_univ] using h.image_connectedComponentIn (mem_univ x)

lemma starK_inj {e : AESCode} (he : e.Nice) {w1 w2 : List ℕ} (hw1 : w1 ∈ e.D) (hw2 : w2 ∈ e.D) :
    starK he (cr e w1) = starK he (cr e w2) ↔ cr e w1 = cr e w2 := by
  constructor
  · intro h
    have hm := γ_mem he hw1 (t := 0) ⟨le_rfl, zero_le_one⟩
    rw [h] at hm
    obtain ⟨u, hu, hc, t, ht, hp⟩ := (mem_starK he).1 hm
    rw [γ_val he hw1 ⟨le_rfl, zero_le_one⟩, P_eq] at hp
    exact hp.1.trans hc
  · intro h; rw [h]

lemma o_preserved {e e' : AESCode} (he : e.Nice) (he' : e'.Nice) (g : X he ≃ₜ X he') :
    g (o he) = o he' := by
  by_contra hne
  obtain ⟨v, hv, hm⟩ := ne_o he' hne
  have h1 : connectedComponent (g (o he)) = {g (o he)} := by
    rw [← homeo_comp, comp_o, image_singleton]
  rw [comp_star he' hm] at h1
  have a := γ_mem he' hv (t := 0) ⟨le_rfl, zero_le_one⟩
  have b := γ_mem he' hv (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [h1] at a b
  exact γ01_ne he' hv (a.trans b.symm)

lemma star_corr {e e' : AESCode} (he : e.Nice) (he' : e'.Nice) (g : X he ≃ₜ X he')
    {w : List ℕ} (hw : w ∈ e.D) : ∃ v ∈ e'.D, g '' starK he (cr e w) = starK he' (cr e' v) := by
  let p := γ he hw 0
  have hp : p ∈ starK he (cr e w) := γ_mem he hw ⟨le_rfl, zero_le_one⟩
  have hgp : g p ≠ o he' := by
    intro h
    rw [← o_preserved he he' g] at h
    exact o_not_mem he _ (g.injective h ▸ hp)
  obtain ⟨v, hv, hm⟩ := ne_o he' hgp
  refine ⟨v, hv, ?_⟩
  rw [← comp_star he hp, homeo_comp, comp_star he' hm]

lemma card_corr {e e' : AESCode} (he : e.Nice) (he' : e'.Nice) (g : X he ≃ₜ X he')
    {w v : List ℕ} (hw : w ∈ e.D) (hv : v ∈ e'.D)
    (h : g '' starK he (cr e w) = starK he' (cr e' v)) :
    Nat.card (Cl e w) = Nat.card (Cl e' v) := by
  have h1 := cut_star_upper he' hv (h ▸ cut_image g (cut_star_lower he hw))
  have h2 : g.symm '' starK he' (cr e' v) = starK he (cr e w) := by
    rw [← h, ← image_comp]; simp
  have h3 := cut_star_upper he hw (h2 ▸ cut_image g.symm (cut_star_lower he' hv))
  rw [Nat.card_prod, Nat.card_prod] at h1 h3
  have := le_antisymm h1 h3
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  omega

lemma cr_mem {e : AESCode} (he : e.Nice) {w : List ℕ} (hw : w ∈ e.D) : cr e w ∈ e.D :=
  (he.1.1 _ _ (cr_spec he hw)).2

lemma cr_cr {e : AESCode} (he : e.Nice) {w : List ℕ} (hw : w ∈ e.D) : cr e (cr e w) = cr e w :=
  (cr_eq he (cr_spec he hw)).symm

theorem iso_of_homeo {e e' : AESCode} (he : e.Nice) (he' : e'.Nice)
    (h : (star e).Space ≃ₜ (star e').Space) : e.Iso e' := by
  classical
  let g : X he ≃ₜ X he' :=
    (homeoRange he (goodLabels_cr he)).symm.trans (h.trans (homeoRange he' (goodLabels_cr he')))
  have corr := fun w (hw : w ∈ e.D) => star_corr he he' g hw
  choose β hβD hβS using corr
  -- compatibility of β with the equivalences
  have compat : ∀ w1 (h1 : w1 ∈ e.D) w2 (h2 : w2 ∈ e.D),
      e.E w1 w2 ↔ e'.E (β w1 h1) (β w2 h2) := by
    intro w1 h1 w2 h2
    rw [← cr_iff he h1 h2, ← cr_iff he' (hβD w1 h1) (hβD w2 h2), ← starK_inj he h1 h2,
      ← starK_inj he' (hβD w1 h1) (hβD w2 h2), ← hβS w1 h1, ← hβS w2 h2]
    exact (image_injective.2 g.injective).eq_iff.symm
  have surjc : ∀ v ∈ e'.D, ∃ w, ∃ hw : w ∈ e.D, e'.E v (β w hw) := by
    intro v hv
    obtain ⟨w, hw, hws⟩ := star_corr he' he g.symm hv
    refine ⟨w, hw, ?_⟩
    have : starK he' (cr e' v) = starK he' (cr e' (β w hw)) := by
      rw [← hβS w hw, ← hws, ← image_comp]; simp
    exact (cr_iff he' hv (hβD w hw)).1 ((starK_inj he' hv (hβD w hw)).1 this)
  have hcard : ∀ r (hr : r ∈ e.D), Nat.card (Cl e r) = Nat.card (Cl e' (β r hr)) :=
    fun r hr => card_corr he he' g hr (hβD r hr) (hβS r hr)
  have σ : ∀ r (hr : r ∈ e.D), Cl e r ≃ Cl e' (β r hr) := fun r hr =>
    haveI := finite_Cl he r; haveI := finite_Cl he' (β r hr)
    Classical.choice (Finite.card_eq.1 (hcard r hr))
  have hσ : ∀ r1 r2 (hr : r1 = r2) (h1 : r1 ∈ e.D) (h2 : r2 ∈ e.D) (a1 : Cl e r1) (a2 : Cl e r2),
      ((σ r1 h1 a1).1 = (σ r2 h2 a2).1 ↔ a1.1 = a2.1) := by
    intro r1 r2 hr; subst hr; intro h1 h2 a1 a2
    constructor
    · intro hh; exact congrArg Subtype.val ((σ r1 h1).injective (Subtype.ext hh))
    · intro hh; rw [Subtype.ext hh]
  let F : e.D → e'.D := fun w =>
    ⟨(σ (cr e w.1) (cr_mem he w.2) ⟨w.1, w.2, he.1.2.2.1 _ _ (cr_spec he w.2)⟩).1,
      (σ (cr e w.1) (cr_mem he w.2) ⟨w.1, w.2, he.1.2.2.1 _ _ (cr_spec he w.2)⟩).2.1⟩
  have hFE : ∀ w : e.D, e'.E (β (cr e w.1) (cr_mem he w.2)) (F w).1 := fun w =>
    (σ (cr e w.1) (cr_mem he w.2) ⟨w.1, w.2, he.1.2.2.1 _ _ (cr_spec he w.2)⟩).2.2
  -- E'-transitivity helpers
  have E'sym := he'.1.2.2.1
  have E'tr := he'.1.2.2.2
  have hcompat : ∀ w1 w2 : e.D, e.E w1.1 w2.1 ↔ e'.E (F w1).1 (F w2).1 := by
    intro w1 w2
    have k1 : e.E w1.1 w2.1 ↔ e.E (cr e w1.1) (cr e w2.1) := by
      rw [← cr_iff he w1.2 w2.2, ← cr_iff he (cr_mem he w1.2) (cr_mem he w2.2), cr_cr he w1.2,
        cr_cr he w2.2]
    rw [k1, compat _ (cr_mem he w1.2) _ (cr_mem he w2.2)]
    constructor
    · intro hh
      exact E'tr _ _ _ (E'sym _ _ (hFE w1)) (E'tr _ _ _ hh (hFE w2))
    · intro hh
      exact E'tr _ _ _ (hFE w1) (E'tr _ _ _ hh (E'sym _ _ (hFE w2)))
  have Finj : Function.Injective F := by
    intro w1 w2 hh
    have hv : (F w1).1 = (F w2).1 := congrArg Subtype.val hh
    have hr : cr e w1.1 = cr e w2.1 := by
      have : e'.E (F w1).1 (F w2).1 := hv ▸ he'.1.2.1 _ (F w1).2
      exact (cr_iff he w1.2 w2.2).2 ((hcompat w1 w2).2 this)
    exact Subtype.ext ((hσ _ _ hr _ _ _ _).1 hv)
  have Fsurj : Function.Surjective F := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw, hvw⟩ := surjc v hv
    let r := cr e w
    have hrD : r ∈ e.D := cr_mem he hw
    have hE1 : e'.E (β r hrD) v := by
      have := (compat r hrD w hw).1 (he.1.2.2.1 _ _ (cr_spec he hw))
      exact E'tr _ _ _ this (E'sym _ _ hvw)
    let a := (σ r hrD).symm ⟨v, hv, hE1⟩
    have hcr : cr e a.1 = r := by
      have := cr_eq he a.2.2
      rw [← this]; exact cr_cr he hw
    refine ⟨⟨a.1, a.2.1⟩, Subtype.ext ?_⟩
    change (σ (cr e a.1) (cr_mem he a.2.1)
      ⟨a.1, a.2.1, he.1.2.2.1 _ _ (cr_spec he a.2.1)⟩).1 = v
    have := (hσ (cr e a.1) r hcr (cr_mem he a.2.1) hrD ⟨a.1, a.2.1,
      he.1.2.2.1 _ _ (cr_spec he a.2.1)⟩ a).2 rfl
    rw [this]
    exact congrArg Subtype.val ((σ r hrD).apply_symm_apply ⟨v, hv, hE1⟩)
  exact ⟨Equiv.ofBijective F ⟨Finj, Fsurj⟩, fun w v => hcompat w v⟩

theorem lemma2 {e e' : AESCode} (he : e.Nice) (he' : e'.Nice) :
    Nonempty ((star e).Space ≃ₜ (star e').Space) ↔ e.Iso e' :=
  ⟨fun ⟨h⟩ => iso_of_homeo he he' h, homeo_of_iso he he'⟩

end Star
end SoficSofic
