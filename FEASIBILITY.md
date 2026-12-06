# FEASIBILITY — conditional Lean formalization of "Conjugacy of sofic/sofic systems is not semidecidable"

Entry: `open-problems-ai-round-1/entries/sofic-sofic-conjugacy-not-semidecidable/entry.tex`.
Project: this folder (Lean v4.37.0-rc1, Mathlib 31ce06ea, packages symlinked, Mathlib not rebuilt).
All definitions and frozen statements: `SoficSofic/Statement.lean`.

## What the formal main theorem says

For M = ℤ (`main_Z`) and M = ℕ (`main_N`), assuming the two hypotheses below:

    ∃ S₀ : SSCode, S₀ valid ∧ Pi01Hard {c | c valid ∧ c conjugate to S₀}
                 ∧ ¬ Sigma01 {c | c valid ∧ c conjugate to S₀}
                 ∧ ¬ Sigma01 {(c, c') | both valid ∧ conjugate}.

* `Sigma01 p := REPred p` (Mathlib), `Pi01 p := REPred (¬p)`,
  `Pi01Hard p := ∀ q : ℕ → Prop, Pi01 q → ManyOneReducible q p` (Mathlib's `ManyOneReducible`:
  a total `Computable` reduction).
* Codes: automata are lists of transitions `(p, a, q)` over ℕ plus initial/final lists; a pair of
  letters is `Nat.pair a b`. These types are `Primcodable` via `Primcodable.ofEquiv` to products of
  lists, so `Computable` is Mathlib's notion.
* A sofic shift is given by a finite labelled graph (labels of bi-infinite resp. right-infinite
  paths). A sofic/sofic code is a pair `(Y, Z)` of such graphs; it is *valid* if `Z ∩ Y²` is an
  equivalence relation on `Y`; its system is `Quot (Z on Y)` with the quotient topology and the
  shift `σ[y] = [σy]`. Conjugacy = homeomorphism commuting with the generators.
* Carousels: `carZ X` on `OnePoint (X × ℤ)`, `s(x,n) = (x,n-1)`; `carN X` on `OnePoint (X × ℕ)`,
  `s(x,n+1) = (x,n)`, `s(x,0) = ∞` (KS's definition, verbatim).

## Hypotheses (explicit `Prop`s, never `axiom`s)

### Hypothesis 1 — `KLL_Hypothesis` (Kuske–Liu–Lohrey, LICS 2010, arXiv:1001.2086, §3)

Verbatim (from the arXiv source, `kll/1.tex`):

> **Proposition (P-equiv).** The set of automatic presentations P with S(P) ≅ E_Good is hard for Π⁰₁.

> E_Good denotes the countably infinite equivalence structure with h(n) = ∞ if
> n ∈ {C(y,z) | y,z ∈ ℕ₊, y ≠ z} and 0 otherwise, C(x,y) = (x+y)² + 3x + y.

Formal form:

    ∀ p : ℕ → Prop, Pi01 p → ∃ f : ℕ → AESCode, Computable f ∧
        ∀ n, (f n).Nice ∧ (p n ↔ (f n) ≅ E_Good)

with `E_Good` defined concretely (`EGood`, `EGoodRel`) and `Nice` = "E ⊆ D² is an equivalence
relation on D and equivalent words have equal length".

Deviations from the published statement, all disclosed:
1. **`Nice` is read off the proof, not the statement.** KLL's reduction outputs E(p₁,p₂) = ℵ₀ copies
   of E(S₁) ⊔ E(S₂) ⊔ E(S₃); E(S) has domain = accepting runs of A[S], equivalence = "same input",
   so equivalent words (runs on the same input) have equal length. The entry's "Properties we need"
   (a),(b) — including the entry's own explicit presentation (b) of the countable union — are folded
   into the hypothesis, not proved in Lean (formalizing KLL's A[p] construction and run counting
   is out of scope). The entry also lists "every class finite" and "domain infinite"; neither is
   assumed: finiteness follows from equal length, and the Lean construction does not need an
   infinite domain (see deviation D1 below).
2. **Π⁰₁-hardness form.** "Hard for Π⁰₁" already means every Π⁰₁ set many-one reduces; KLL obtain
   this from the Π⁰₁-complete "never equal" polynomial pairs (via MRDP, which is part of their proof).
   The hypothesis states it in that standard form; MRDP is not an extra assumption. The only ingredient
   taken from the proof rather than the statement is `Nice` (plus the routine presentation of the
   ℵ₀-fold union).
3. **Presentation format.** KLL's convolution pads with ⋄; we code ⋄ as 0 and letter a as a+1
   (`conv`). Any of the usual formats translates computably.
4. The fixed target structure (entry: E₀ = E(x₁, x₁+x₂)) is not needed as a separate assumption:
   applying the hypothesis to `p := True` yields a Nice presentation of E_Good.

### Hypothesis 2 — `KS_Hypothesis_Z`, `KS_Hypothesis_N` (Kopra–Salo, arXiv:2105.06767)

Verbatim (author source, `SubshiftPerSubshiftClean1234.tex`):

> **Theorem (leftrightsystem).** Let X be a compact automatic space. Then (↔X, ↔s) and (→X, →s) are
> sofically presented.

> An S/Q-automatic space is a topological space of the form Y/Z where for some finite alphabet A,
> Y ⊂ A^ℕ is ω-automatic and Z ⊂ Y² is a closed ω-automatic equivalence relation. [...] The
> compact automatic spaces are precisely the closed/closed-automatic spaces.

Formal form (ℤ; ℕ is identical with `ValidN`, `sysN`, `carN`):

    ∃ g : CASCode → SSCode, Computable g ∧
        ∀ c, c.Valid → (g c).ValidZ ∧ Conj (g c).sysZ (carZ c.Space)

Deviations:
1. **Effectivity.** The published statement does not say "computable"; the entry's paraphrase does
   ("presentations are computed from automata for X") and the KS proof is an explicit automaton
   construction (configurations ^∞# x, relation checking the last # and the tails). So the
   hypothesis is the effective reading of the theorem as proved.
2. **Formats.** Compact automatic spaces are coded by two Büchi automata (`CASCode.Valid`: Y closed,
   Z ⊆ Y² closed equivalence relation); sofic shifts by labelled graphs (KS say "a finite-state
   automaton for its language", interconvertible computably; Lind–Marcus).
3. The hypothesis quantifies over all valid codes (as the theorem does), not just the star spaces.

## What is proved in Lean (no further assumptions)

* `not_sigma01_of_pi01Hard` — Π⁰₁-hard ⇒ not Σ⁰₁ (via Mathlib's `halting_problem_not_re`).
* `carousel_Z_iff`, `carousel_N_iff` — Lemma 1, for arbitrary topological spaces (the proof
  constructs the inverse from φ⁻¹, so neither compactness nor Hausdorffness is needed).
* `starSpace_reduction` — the entry's Section "From equivalence structures to compact automatic
  spaces" and Lemma 2: an explicit computable map E ↦ A_E (two Büchi automata built from the KLL
  automata), A_E is a valid compact automatic space (Y closed, Z closed, Z an equivalence relation
  on Y, Z ⊆ Y²), and for Nice e, e': A_e ≅ A_e' iff e ≅ e'. The construction itself lives in a
  proof file (not frozen); the frozen statement is construction-agnostic.
* `main_Z`, `main_N` — composition of the reductions.

### Deviations of the Lean construction from the entry (all inside proved material)

* **D1. Points at infinity.** The entry takes Y = closure of D#{0,1}^ℕ, i.e. Y_∞ = sequences all of
  whose prefixes are prefixes of D-words (needs trimming of the automaton). We take instead
  Y = D#{0,1}^ℕ ∪ (Σ ∪ {⋆})^ℕ, with Σ = letters occurring in D's automaton and ⋆ a fresh letter;
  Y_∞ := (Σ ∪ {⋆})^ℕ is collapsed to one point ∞. Still closed, the quotient is still
  {∞} ⊔ stars, and ⋆ makes Y_∞ nonempty without assuming D infinite.
* **D2. Equal length** makes Z_mid read E's automaton on unpadded letters only; padded
  transitions are discarded (sent to an unreachable state).
* **D3. Lemma 2 invariant.** "Star with 2n arms" is detected by: the largest N such that removing
  one point leaves a set partitioned into N nonempty relatively open pieces (= 2n). Components are
  identified as in the entry (stars are connected clopen; {∞} is the remaining component).
  Lemma 2 is proved directly as A_E ≅ A_E' ⇔ (D,E) ≅ (D',E') (bypassing h_E).
* **D4. Arcs (as built).** r(x) = Σ x_i 2^{-i-1} is Mathlib's `Real.ofDigits` (base 2); we prove
  r(x) = r(x') ⇔ x = x' or {x,x'} = {u01^ω, u10^ω}. Connectedness is obtained from an explicit
  continuous injective map Φ : A_E → (List ℕ → ℝ×ℝ), a closed embedding since A_E is compact. Under
  Φ each arc is the continuous image of an interval. (Pre-proof plan was to factor the quotient map
  through r; not needed.)

## Risk / effort (pre-proof estimate)

Statement compiles. Estimated proof size ~3–4k lines; the heavy parts are the run analysis of the
Büchi automata (union / concatenation / relabelling lemmas), closedness, the binary-expansion
identification r(x) = r(x') ⇔ (equal or the two expansions of a dyadic), and the component /
cut-point argument for Lemma 2. Lemma 1 and the arithmetical part are small.

## Statement adversary (12-06): FAITHFUL WITH FIXES
No Lean statement changes. Wording fix above (MRDP not an extra assumption) applied.
Plain-language sentence for the README (adversary's wording): "The Lean theorem assumes two published
results as explicit hypotheses, each in a slightly sharpened form that is read off the published proof
rather than the published statement: (1) Kuske–Liu–Lohrey's theorem that isomorphism to the structure
E_Good is Π⁰₁-hard, in the form 'every Π⁰₁ set reduces computably to it, via equivalence structures in
which equivalent words have equal length'; and (2) Kopra–Salo's theorem that the carousel of a compact
automatic space is sofically presented, in the form 'a sofic/sofic presentation of the carousel can be
computed from automata for the space'. Everything else is proved in Lean."

## Outcome (6 Dec 2026, 13:16 CST)
All frozen statements proved; Statement.lean unchanged since the adversary check. `lake build`
succeeds (only the frozen `sorry`s in Statement.lean); Check.lean matches every frozen statement;
Axioms.lean: propext, Classical.choice, Quot.sound only. Sanity.lean: a concrete Nice presentation,
its valid star space, valid sofic/sofic codes (ℤ and ℕ). ~3100 lines. The deviation D3 was realised
via an explicit model: A_E ≅ Φ(Y) ⊆ (List ℕ → ℝ×ℝ), Φ(w#x) = (class marker at cr(w), r(x)−½ at w).
