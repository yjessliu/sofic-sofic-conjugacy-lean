/- Section "From equivalence structures to compact automatic spaces" + Lemma 2, assembled. -/
import SoficSofic.Lemma2
import SoficSofic.Computab

namespace SoficSofic

theorem starSpace_reduction' :
    ∃ A : AESCode → CASCode, Computable A ∧ (∀ e, e.Nice → (A e).Valid) ∧
      ∀ e e', e.Nice → e'.Nice → (Nonempty ((A e).Space ≃ₜ (A e').Space) ↔ e.Iso e') :=
  ⟨Star.star, Star.computable_star, fun _ he => Star.star_valid he,
    fun _ _ he he' => Star.lemma2 he he'⟩

end SoficSofic
