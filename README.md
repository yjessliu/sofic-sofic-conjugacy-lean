# Conjugacy of sofic/sofic systems is not semidecidable: a conditional Lean formalization

> **Status.** Proved by Claude (Anthropic) agents in a human-designed research program. The mathematics, the Lean code and this README
> were produced by Claude agents in an automated research program. No human expert has checked the mathematics. The Lean
> statement was reviewed against the mathematics by an independent AI reviewer (verdict: faithful, wording fixes applied),
> and the Lean kernel checks the proof. Two published results are assumed as explicit hypotheses (see below).

Write-up: aiXiv:2612.02321, https://aixiv.online/abs/2612.02321
Lean 4 (v4.37.0-rc1) + Mathlib (31ce06ea). Status, 6 Dec 2026: **complete. It builds with no
`sorry` outside the frozen statement file, and no axioms beyond Lean's standard three.**

## Terms in one line each

* **Sofic/sofic system:** a dynamical system obtained from a sofic shift (sequences readable along paths of a finite labelled graph) by identifying points according to a second sofic shift.
* **Carousel of a space X:** countably many copies of X indexed by ℤ (or ℕ), plus one point ∞, with the map shifting each copy one step towards ∞.
* **Semidecidable (Σ⁰₁):** some program halts exactly on the yes-instances.
* **Π⁰₁-hard:** every problem whose *no*-instances are semidecidable reduces to it by a computable map. Such a problem cannot be semidecidable, because the complement of the halting problem would then be semidecidable.

## What is assumed

The Lean theorem assumes two published results as explicit hypotheses, each in a slightly
sharpened form that is read off the published proof rather than the published statement:

1. Kuske–Liu–Lohrey's theorem that isomorphism to the structure E_Good is Π⁰₁-hard, in the form
   "every Π⁰₁ set reduces computably to it, via equivalence structures in which equivalent
   words have equal length".
2. Kopra–Salo's theorem that the carousel of a compact automatic space is sofically presented,
   in the form "a sofic/sofic presentation of the carousel can be computed from automata for
   the space".

Everything else is proved in Lean.

Both hypotheses are ordinary propositions (`KLL_Hypothesis`, `KS_Hypothesis_Z`,
`KS_Hypothesis_N` in `SoficSofic/Statement.lean`), not `axiom`s. The main theorems take them
as arguments. `FEASIBILITY.md` quotes the published statements word for word and lists each
place where the hypotheses differ from them.

## What is proved

For actions of ℤ (`main_Z`) and of ℕ (`main_N`), assuming the hypotheses, there is a valid
sofic/sofic presentation S₀ such that:

* the set of valid presentations conjugate to S₀ is Π⁰₁-hard (every Π⁰₁ subset of ℕ reduces to
  it by a total computable function);
* that set is not semidecidable (not recursively enumerable);
* the conjugacy problem itself (pairs of valid presentations that are conjugate) is not
  semidecidable.

"Computable", "recursively enumerable" and "many-one reducible" are Mathlib's own notions
(`Computable`, `REPred`, `ManyOneReducible`).

**Validity is part of these sets.** The sets above contain only *valid* presentations, so one
might worry that the hardness comes from recognising validity rather than conjugacy. It does
not. Validity of a code is decidable: it asks that Z ∩ Y² be reflexive, symmetric and transitive
on Y, and each of these is an inclusion between sofic shifts, which can be checked. Moreover, the
reduction built in `main_generic` (`Main.lean`) outputs only valid codes, so the hardness is
about conjugacy among valid systems. Neither of these two facts is stated as a separate theorem
in Lean; the second is visible in the proof of `main_generic`, and the first is a remark.

The steps that the entry proves itself are separate theorems:

Numbering: the "Lemma 1", "Lemma 2" and "Section 5" below are Lemma 3 (carousels determine the
space), Lemma 4 (stars) and Section 4.3 (from equivalence structures to compact automatic spaces)
of the posted write-up, aiXiv:2612.02321. "Theorem 1" is the same in both.

Convention: the names without a prime (`main_Z`, ...) are the frozen statements in
`Statement.lean`, whose bodies are `sorry`. The proofs are the primed names (`main_Z'`, ...),
and `Check.lean` checks that each one has exactly the type of its frozen statement. Run
`#print axioms` on the primed names (as `Axioms.lean` does). On the unprimed names it shows
`sorryAx`.

| Entry | Lean proof | File |
|---|---|---|
| Π⁰₁-hard ⇒ not Σ⁰₁ | `not_sigma01_of_pi01Hard'` | `Arith.lean` (uses Mathlib's halting problem) |
| Lemma 1 (carousels conjugate ⇔ spaces homeomorphic) | `carousel_Z_iff'`, `carousel_N_iff'` | `Carousel.lean` |
| The star space A_E: its automata, closedness, Z is an equivalence relation | `Star.star`, `Star.star_valid` | `StarCons.lean`, `Geom.lean` |
| Lemma 2 (A_E ≅ A_E' ⇔ E ≅ E') | `Star.lemma2` | `Stars.lean`, `Lemma2.lean` |
| The reduction is computable | `Star.computable_star` (it is in fact primitive recursive) | `Computab.lean` |
| Section 5 combined (frozen form) | `starSpace_reduction'` | `StarSpace.lean` |
| Theorem 1 | `main_Z'`, `main_N'` | `Main.lean` |

`Check.lean` checks each proved theorem against the type of the frozen statement in
`Statement.lean`. `Axioms.lean` prints the axioms used: only `propext`, `Classical.choice` and
`Quot.sound`. `Sanity.lean` checks that the definitions are not vacuous. It gives a concrete
presentation satisfying the "equal length" condition, a valid star space, and a valid
sofic/sofic code for each of ℤ and ℕ. It shows only that the conditions used in the
hypotheses can be satisfied. It does not show that the two hypotheses are true. That rests on
the published papers.

## Where the Lean proof differs from the entry (the result is unchanged)

* **Points at infinity.** The entry collapses the closure of D#{0,1}^ℕ to one point. The Lean
  construction instead uses Y = D#{0,1}^ℕ ∪ (Σ ∪ {⋆})^ℕ and collapses the second part. This
  avoids trimming automata, and the entry's "D infinite" condition is not needed.
* **Lemma 1** is proved for all topological spaces, not only compact metrizable ones.
* **Lemma 2** is proved directly as "A_E ≅ A_E' ⇔ (D,E) ≅ (D',E')", without counting classes h_E.
  - The space A_E is shown to be homeomorphic to an explicit subset of ℝ²-valued functions on
    words.
  - A star with 2n arms is recognised as follows: the largest number of pieces left after
    removing one point is 2n.
* **Finite classes** are not assumed separately; they follow from "equivalent words have equal
  length".

## Files

`Statement.lean` (definitions + frozen statements), `Arith`, `Carousel`, `Automata` (union /
relabel / concatenation of Büchi automata), `StarCons` (the construction and its language),
`Reals` (binary expansions: r(x) = r(x') ⇔ equal or u01^ω/u10^ω), `Geom` (closedness, the map
to the model, validity), `Cut` (the cut-point invariant), `Stars`, `Lemma2`, `Computab`,
`StarSpace`, `Main`, `Check`, `Sanity`; about 3100 lines in all.

Build: `lake exe cache get` (downloads compiled Mathlib), `lake build`, then `lake env lean Axioms.lean`.

## The paper

The accompanying AI-generated note is in `paper/sofic-sofic-conjugacy-not-semidecidable.pdf`; it is the version posted as aiXiv:2612.02321 v1 (https://aixiv.online/abs/2612.02321).

## Author

Jessica Liu, CUNY Graduate Center.
