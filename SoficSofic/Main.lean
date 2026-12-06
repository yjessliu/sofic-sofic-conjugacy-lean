/- Theorem 1: composition of the reductions. -/
import SoficSofic.Arith
import SoficSofic.Carousel
import SoficSofic.StarSpace

namespace SoficSofic

lemma conj_refl {X : Type} [TopologicalSpace X] (f : X → X) : Conj f f :=
  ⟨Homeomorph.refl X, fun _ => rfl⟩

lemma conj_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y}
    (h : Conj f g) : Conj g f := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, conjZ_symm φ hφ⟩

lemma conj_trans {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {f : X → X} {g : Y → Y} {k : W → W} (h₁ : Conj f g) (h₂ : Conj g k) : Conj f k := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  exact ⟨φ.trans ψ, fun x => by simp [hφ, hψ]⟩

lemma isoTo_iff_iso {e e₀ : AESCode} {α : Type} {r : α → α → Prop} (h₀ : e₀.IsoTo r) :
    e.IsoTo r ↔ e.Iso e₀ := by
  obtain ⟨g, hg⟩ := h₀
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.trans g.symm, fun w v => by
      rw [hf, hg]; simp⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.trans g, fun w v => by rw [hf, hg]; rfl⟩

lemma pi01_true : Pi01 (fun _ : ℕ => True) := by
  unfold Pi01
  exact REPred.of_eq (Partrec.none (α := ℕ) (σ := Unit)).dom_re (fun _ => by simp)

/-- The common skeleton of `main_Z` and `main_N`. -/
lemma main_generic (hKLL : KLL_Hypothesis) {Sys : SSCode → Prop}
    {SConj : SSCode → SSCode → Prop}
    (g : CASCode → SSCode) (hgc : Computable g)
    (hg : ∀ c c', c.Valid → c'.Valid →
      Sys (g c) ∧ (SConj (g c) (g c') ↔ Nonempty (c.Space ≃ₜ c'.Space))) :
    ∃ S₀ : SSCode, Sys S₀ ∧ Pi01Hard (fun c => Sys c ∧ SConj c S₀) := by
  obtain ⟨A, hAc, hAv, hAiso⟩ := starSpace_reduction'
  obtain ⟨f₀, -, hf₀⟩ := hKLL _ pi01_true
  obtain ⟨hN₀, hG₀⟩ := hf₀ 0
  have hG₀' : (f₀ 0).IsoTo EGoodRel := hG₀.1 trivial
  refine ⟨g (A (f₀ 0)), (hg _ _ (hAv _ hN₀) (hAv _ hN₀)).1, fun q hq => ?_⟩
  obtain ⟨f, hfc, hf⟩ := hKLL q hq
  refine ⟨fun n => g (A (f n)), hgc.comp (hAc.comp hfc), fun n => ?_⟩
  obtain ⟨hN, hqn⟩ := hf n
  have hv := hg _ _ (hAv _ hN) (hAv _ hN₀)
  rw [hqn, isoTo_iff_iso hG₀', ← hAiso _ _ hN hN₀, ← hv.2]
  exact ⟨fun h => ⟨hv.1, h⟩, fun h => h.2⟩

theorem main_Z' (hKLL : KLL_Hypothesis) (hKS : KS_Hypothesis_Z) :
    ∃ S₀ : SSCode, S₀.ValidZ ∧ Pi01Hard (ConjToZ S₀) ∧ ¬ Sigma01 (ConjToZ S₀) ∧
      ¬ Sigma01 ConjPairZ := by
  obtain ⟨g, hgc, hg⟩ := hKS
  obtain ⟨S₀, hS₀, hhard⟩ := main_generic (Sys := SSCode.ValidZ)
    (SConj := fun c c' => Conj c.sysZ c'.sysZ) hKLL g hgc (fun c c' hc hc' => by
      refine ⟨(hg c hc).1, ?_⟩
      rw [← carousel_Z_iff' c.Space c'.Space]
      exact ⟨fun h => conj_trans (conj_symm (hg c hc).2) (conj_trans h (hg c' hc').2),
        fun h => conj_trans (hg c hc).2 (conj_trans h (conj_symm (hg c' hc').2))⟩)
  have hard : Pi01Hard (ConjToZ S₀) := hhard
  refine ⟨S₀, hS₀, hard, not_sigma01_of_pi01Hard' hard, fun hpair => ?_⟩
  apply not_sigma01_of_pi01Hard' hard
  refine sigma01_of_reducible ⟨fun c => (c, S₀),
    Computable.pair Computable.id (Computable.const _), fun c => ?_⟩ hpair
  simp only [ConjToZ, ConjPairZ]
  exact ⟨fun h => ⟨h.1, hS₀, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem main_N' (hKLL : KLL_Hypothesis) (hKS : KS_Hypothesis_N) :
    ∃ S₀ : SSCode, S₀.ValidN ∧ Pi01Hard (ConjToN S₀) ∧ ¬ Sigma01 (ConjToN S₀) ∧
      ¬ Sigma01 ConjPairN := by
  obtain ⟨g, hgc, hg⟩ := hKS
  obtain ⟨S₀, hS₀, hhard⟩ := main_generic (Sys := SSCode.ValidN)
    (SConj := fun c c' => Conj c.sysN c'.sysN) hKLL g hgc (fun c c' hc hc' => by
      refine ⟨(hg c hc).1, ?_⟩
      rw [← carousel_N_iff' c.Space c'.Space]
      exact ⟨fun h => conj_trans (conj_symm (hg c hc).2) (conj_trans h (hg c' hc').2),
        fun h => conj_trans (hg c hc).2 (conj_trans h (conj_symm (hg c' hc').2))⟩)
  have hard : Pi01Hard (ConjToN S₀) := hhard
  refine ⟨S₀, hS₀, hard, not_sigma01_of_pi01Hard' hard, fun hpair => ?_⟩
  apply not_sigma01_of_pi01Hard' hard
  refine sigma01_of_reducible ⟨fun c => (c, S₀),
    Computable.pair Computable.id (Computable.const _), fun c => ?_⟩ hpair
  simp only [ConjToN, ConjPairN]
  exact ⟨fun h => ⟨h.1, hS₀, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end SoficSofic
