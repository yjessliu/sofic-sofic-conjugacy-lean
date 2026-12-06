/- Arithmetical part: Π⁰₁-hard ⇒ not Σ⁰₁. -/
import SoficSofic.Statement

namespace SoficSofic

open Nat.Partrec

theorem REPred.comp' {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop}
    (hp : REPred p) {f : α → β} (hf : Computable f) : REPred fun a => p (f a) :=
  (Partrec.comp hp hf : _)

/-- The complement of the halting problem, as a predicate on ℕ. -/
def notHalt (n : ℕ) : Prop := ¬ (Code.eval (Denumerable.ofNat Code n) 0).Dom

theorem pi01_notHalt : Pi01 notHalt := by
  unfold Pi01 notHalt
  refine REPred.of_eq (REPred.comp' (ComputablePred.halting_problem_re 0)
    (Computable.ofNat Code)) ?_
  intro n; simp

theorem not_sigma01_notHalt : ¬ Sigma01 notHalt := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  refine REPred.of_eq (REPred.comp' h (Computable.encode (α := Code))) ?_
  intro c; simp [notHalt]

theorem sigma01_of_reducible {α β : Type} [Primcodable α] [Primcodable β] {p : α → Prop}
    {q : β → Prop} (h : ManyOneReducible p q) (hq : Sigma01 q) : Sigma01 p := by
  obtain ⟨f, hf, hfq⟩ := h
  exact REPred.of_eq (REPred.comp' hq hf) fun a => (hfq a).symm

theorem not_sigma01_of_pi01Hard' {α : Type} [Primcodable α] {p : α → Prop} (h : Pi01Hard p) :
    ¬ Sigma01 p := fun hp =>
  not_sigma01_notHalt (sigma01_of_reducible (h _ pi01_notHalt) hp)

end SoficSofic
