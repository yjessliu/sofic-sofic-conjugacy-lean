/- Lemma 1: carousels are conjugate iff the spaces are homeomorphic. -/
import SoficSofic.Statement

namespace SoficSofic

open OnePoint Topology

lemma onePoint_cases {X : Type} (p : OnePoint X) : p = ∞ ∨ ∃ q : X, p = ↑q := by
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe q => exact Or.inr ⟨q, rfl⟩

section Z
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

@[simp] lemma carZ_infty (X : Type) : carZ X ∞ = ∞ := rfl
@[simp] lemma carZ_coe (X : Type) (a : X) (n : ℤ) :
    carZ X ((a, n) : OnePoint (X × ℤ)) = ((a, n - 1) : OnePoint (X × ℤ)) := rfl

lemma carZ_fix {X : Type} {p : OnePoint (X × ℤ)} (h : carZ X p = p) : p = ∞ := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    obtain ⟨a, n⟩ := q
    simp only [carZ_coe, OnePoint.coe_eq_coe, Prod.mk.injEq] at h
    omega

lemma carZ_iter (X : Type) (k : ℕ) (a : X) (n : ℤ) :
    (carZ X)^[k] ((a, n) : OnePoint (X × ℤ)) = ((a, n - k) : OnePoint (X × ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, carZ_coe, OnePoint.coe_eq_coe, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    push_cast; ring

/-- The structure of a conjugacy of ℤ-carousels: it maps level `n` to "level `ν + n`". -/
lemma conjZ_formula (φ : OnePoint (A × ℤ) → OnePoint (B × ℤ))
    (hφ : ∀ x, φ (carZ A x) = carZ B (φ x)) (hinj : Function.Injective φ) :
    ∃ F : A → B × ℤ, ∀ a n, φ ((a, n) : OnePoint (A × ℤ)) = (((F a).1, (F a).2 + n) : OnePoint _) := by
  have hinf : φ ∞ = ∞ := carZ_fix (by rw [← hφ]; rfl)
  have hne : ∀ a : A, φ ((a, (0:ℤ)) : OnePoint (A × ℤ)) ≠ ∞ := fun a h =>
    OnePoint.coe_ne_infty _ (hinj (h.trans hinf.symm))
  have hex : ∀ a : A, ∃ q : B × ℤ, φ ((a, (0:ℤ)) : OnePoint (A × ℤ)) = (q : OnePoint _) := by
    intro a
    rcases onePoint_cases (φ ((a, (0:ℤ)) : OnePoint (A × ℤ))) with h | ⟨q, h⟩
    · exact absurd h (hne a)
    · exact ⟨q, h⟩
  choose F hF using hex
  refine ⟨F, fun a n => ?_⟩
  have hsc : Function.Semiconj φ (carZ A) (carZ B) := hφ
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · -- φ(a,k) is some point whose k-th shift is F a
    have h1 := hsc.iterate_right k ((a, (k : ℤ)) : OnePoint (A × ℤ))
    rw [carZ_iter] at h1
    simp only [sub_self] at h1
    rw [hF] at h1
    rcases onePoint_cases (φ ((a, (k : ℤ)) : OnePoint (A × ℤ))) with h | ⟨q, h⟩
    · rw [h] at h1
      have : ∀ j : ℕ, (carZ B)^[j] ∞ = ∞ := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [this] at h1; exact absurd h1 (OnePoint.coe_ne_infty _)
    · rw [h] at h1
      obtain ⟨b, m⟩ := q
      rw [carZ_iter, OnePoint.coe_eq_coe] at h1
      rw [h1]; simpa using h
  · have h1 := hsc.iterate_right k ((a, (0:ℤ)) : OnePoint (A × ℤ))
    rw [carZ_iter, hF, carZ_iter] at h1
    simpa [sub_eq_add_neg] using h1

lemma conjZ_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hc : ∀ x, h (f x) = g (h x)) : ∀ y, h.symm (g y) = f (h.symm y) := by
  intro y
  apply h.injective
  rw [hc, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

lemma conjZ_homeo_of (φ : OnePoint (A × ℤ) ≃ₜ OnePoint (B × ℤ))
    (hφ : ∀ x, φ (carZ A x) = carZ B (φ x)) : Nonempty (A ≃ₜ B) := by
  obtain ⟨F, hF⟩ := conjZ_formula φ hφ φ.injective
  obtain ⟨G, hG⟩ := conjZ_formula φ.symm (conjZ_symm φ hφ) φ.symm.injective
  have emb : IsEmbedding ((↑) : B × ℤ → OnePoint (B × ℤ)) := isOpenEmbedding_coe.isEmbedding
  have emb' : IsEmbedding ((↑) : A × ℤ → OnePoint (A × ℤ)) := isOpenEmbedding_coe.isEmbedding
  have hFc : Continuous F := by
    rw [emb.continuous_iff]
    have : ((↑) : B × ℤ → OnePoint (B × ℤ)) ∘ F =
        φ ∘ (fun a : A => ((a, (0:ℤ)) : OnePoint (A × ℤ))) := by
      funext a; simp [hF]
    rw [this]
    exact φ.continuous.comp (isOpenEmbedding_coe.continuous.comp (by fun_prop))
  have hGc : Continuous G := by
    rw [emb'.continuous_iff]
    have : ((↑) : A × ℤ → OnePoint (A × ℤ)) ∘ G =
        φ.symm ∘ (fun b : B => ((b, (0:ℤ)) : OnePoint (B × ℤ))) := by
      funext b; simp [hG]
    rw [this]
    exact φ.symm.continuous.comp (isOpenEmbedding_coe.continuous.comp (by fun_prop))
  have hGF : ∀ a, (G (F a).1).1 = a := by
    intro a
    have h1 : φ.symm (φ ((a, (0:ℤ)) : OnePoint (A × ℤ))) = ((a, (0:ℤ)) : OnePoint (A × ℤ)) :=
      φ.symm_apply_apply _
    rw [hF, hG, OnePoint.coe_eq_coe] at h1
    exact (Prod.mk.inj h1).1
  have hFG : ∀ b, (F (G b).1).1 = b := by
    intro b
    have h1 : φ (φ.symm ((b, (0:ℤ)) : OnePoint (B × ℤ))) = ((b, (0:ℤ)) : OnePoint (B × ℤ)) :=
      φ.apply_symm_apply _
    rw [hG, hF, OnePoint.coe_eq_coe] at h1
    exact (Prod.mk.inj h1).1
  exact ⟨⟨⟨fun a => (F a).1, fun b => (G b).1, hGF, hFG⟩, continuous_fst.comp hFc,
    continuous_fst.comp hGc⟩⟩

theorem carousel_Z_iff' (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    Conj (carZ A) (carZ B) ↔ Nonempty (A ≃ₜ B) := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact conjZ_homeo_of φ hφ
  · rintro ⟨h⟩
    refine ⟨(h.prodCongr (Homeomorph.refl ℤ)).onePointCongr, fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q => obtain ⟨a, n⟩ := q; rfl

end Z

section N
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

@[simp] lemma carN_infty (X : Type) : carN X ∞ = ∞ := rfl
@[simp] lemma carN_coe_zero (X : Type) (a : X) :
    carN X ((a, 0) : OnePoint (X × ℕ)) = ∞ := rfl
@[simp] lemma carN_coe_succ (X : Type) (a : X) (n : ℕ) :
    carN X ((a, n + 1) : OnePoint (X × ℕ)) = ((a, n) : OnePoint (X × ℕ)) := rfl

lemma carN_fix {X : Type} {p : OnePoint (X × ℕ)} (h : carN X p = p) : p = ∞ := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    obtain ⟨a, n⟩ := q
    cases n with
    | zero => exact absurd h.symm (OnePoint.coe_ne_infty _)
    | succ n =>
      simp only [carN_coe_succ, OnePoint.coe_eq_coe, Prod.mk.injEq] at h
      omega

lemma carN_pre_infty {X : Type} {p : OnePoint (X × ℕ)} (h : carN X p = ∞) (hp : p ≠ ∞) :
    ∃ a : X, p = ((a, 0) : OnePoint (X × ℕ)) := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe q =>
    obtain ⟨a, n⟩ := q
    cases n with
    | zero => exact ⟨a, rfl⟩
    | succ n => exact absurd h (OnePoint.coe_ne_infty _)

omit [TopologicalSpace A] [TopologicalSpace B] in
lemma conjN_formula (φ : OnePoint (A × ℕ) → OnePoint (B × ℕ))
    (hφ : ∀ x, φ (carN A x) = carN B (φ x)) (hinj : Function.Injective φ) :
    ∃ F : A → B, ∀ a, φ ((a, 0) : OnePoint (A × ℕ)) = ((F a, 0) : OnePoint _) := by
  have hinf : φ ∞ = ∞ := carN_fix (by rw [← hφ]; rfl)
  have hex : ∀ a : A, ∃ b : B, φ ((a, 0) : OnePoint (A × ℕ)) = ((b, 0) : OnePoint _) := by
    intro a
    have h1 : carN B (φ ((a, 0) : OnePoint (A × ℕ))) = ∞ := by rw [← hφ, carN_coe_zero, hinf]
    have hne : φ ((a, 0) : OnePoint (A × ℕ)) ≠ ∞ := fun h =>
      OnePoint.coe_ne_infty _ (hinj (h.trans hinf.symm))
    obtain ⟨b, hb⟩ := carN_pre_infty h1 hne
    exact ⟨b, hb⟩
  choose F hF using hex
  exact ⟨F, hF⟩

lemma conjN_homeo_of (φ : OnePoint (A × ℕ) ≃ₜ OnePoint (B × ℕ))
    (hφ : ∀ x, φ (carN A x) = carN B (φ x)) : Nonempty (A ≃ₜ B) := by
  obtain ⟨F, hF⟩ := conjN_formula φ hφ φ.injective
  obtain ⟨G, hG⟩ := conjN_formula φ.symm (conjZ_symm φ hφ) φ.symm.injective
  have embB : IsEmbedding (fun b : B => ((b, 0) : OnePoint (B × ℕ))) :=
    isOpenEmbedding_coe.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have embA : IsEmbedding (fun a : A => ((a, 0) : OnePoint (A × ℕ))) :=
    isOpenEmbedding_coe.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hFc : Continuous F := by
    rw [embB.continuous_iff]
    have : (fun b : B => ((b, 0) : OnePoint (B × ℕ))) ∘ F =
        φ ∘ (fun a : A => ((a, 0) : OnePoint (A × ℕ))) := by
      funext a; simp [hF]
    rw [this]; exact φ.continuous.comp embA.continuous
  have hGc : Continuous G := by
    rw [embA.continuous_iff]
    have : (fun a : A => ((a, 0) : OnePoint (A × ℕ))) ∘ G =
        φ.symm ∘ (fun b : B => ((b, 0) : OnePoint (B × ℕ))) := by
      funext b; simp [hG]
    rw [this]; exact φ.symm.continuous.comp embB.continuous
  have hGF : ∀ a, G (F a) = a := by
    intro a
    have h1 : φ.symm (φ ((a, 0) : OnePoint (A × ℕ))) = ((a, 0) : OnePoint (A × ℕ)) :=
      φ.symm_apply_apply _
    rw [hF, hG, OnePoint.coe_eq_coe] at h1
    exact (Prod.mk.inj h1).1
  have hFG : ∀ b, F (G b) = b := by
    intro b
    have h1 : φ (φ.symm ((b, 0) : OnePoint (B × ℕ))) = ((b, 0) : OnePoint (B × ℕ)) :=
      φ.apply_symm_apply _
    rw [hG, hF, OnePoint.coe_eq_coe] at h1
    exact (Prod.mk.inj h1).1
  exact ⟨⟨⟨F, G, hGF, hFG⟩, hFc, hGc⟩⟩

theorem carousel_N_iff' (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    Conj (carN A) (carN B) ↔ Nonempty (A ≃ₜ B) := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact conjN_homeo_of φ hφ
  · rintro ⟨h⟩
    refine ⟨(h.prodCongr (Homeomorph.refl ℕ)).onePointCongr, fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty => rfl
    | coe q =>
      obtain ⟨a, n⟩ := q
      cases n <;> rfl

end N

end SoficSofic
