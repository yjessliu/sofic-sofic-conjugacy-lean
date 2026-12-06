/-
  Statement.lean — definitions and frozen statements for the conditional formalization of

    "Conjugacy of sofically presented dynamical systems is not semidecidable"
    (entry sofic-sofic-conjugacy-not-semidecidable, Dec 2026).

  Two published results that the entry only CITES are explicit hypotheses (never `axiom`s):
    * `KLL_Hypothesis`  — Kuske–Liu–Lohrey, LICS 2010, Prop. "P-equiv" (+ properties of its proof,
                          + Matiyasevich), see FEASIBILITY.md for the verbatim quote and deviations;
    * `KS_Hypothesis_Z`, `KS_Hypothesis_N` — Kopra–Salo, arXiv:2105.06767, Thm. "leftrightsystem"
                          (effective form), see FEASIBILITY.md.
  Everything the entry proves itself is stated here as a theorem (proved in other files):
    * `not_sigma01_of_pi01Hard`  (Π⁰₁-hard ⇒ not semidecidable),
    * `carousel_Z_iff`, `carousel_N_iff` (Lemma 1),
    * `starSpace_reduction` (Section "From equivalence structures to compact automatic spaces":
       the star space is a valid compact automatic space, computable from the presentation,
       closedness, Lemma 2),
    * `main_Z`, `main_N` (Theorem 1).

  Coding conventions: letters and automaton states are natural numbers; a pair of letters
  (a, b) is the letter `Nat.pair a b`.  Toolchain v4.37.0-rc1, Mathlib 31ce06ea.
-/
import Mathlib

open Topology

namespace SoficSofic

/-! ## 1. Arithmetical hierarchy (minimal, via Mathlib's `REPred` and `ManyOneReducible`) -/

/-- Σ⁰₁ = recursively enumerable = semidecidable. -/
def Sigma01 {α : Type} [Primcodable α] (p : α → Prop) : Prop := REPred p

/-- Π⁰₁ = complement is recursively enumerable. -/
def Pi01 {α : Type} [Primcodable α] (p : α → Prop) : Prop := REPred fun a => ¬ p a

/-- Π⁰₁-hard: every Π⁰₁ subset of ℕ many-one reduces (by a total computable function) to `p`. -/
def Pi01Hard {α : Type} [Primcodable α] (p : α → Prop) : Prop :=
  ∀ q : ℕ → Prop, Pi01 q → ManyOneReducible q p

/-! ## 2. Finite and Büchi automata, coded by lists of natural numbers -/

/-- An automaton code: transitions `(p, a, q)` (from state `p`, reading letter `a`, to state `q`),
initial states, final (= accepting) states.  Used both as an NFA on finite words and as a
Büchi automaton on infinite words. -/
structure Aut where
  trans : List (ℕ × ℕ × ℕ)
  init : List ℕ
  final : List ℕ

def Aut.equivTuple : Aut ≃ List (ℕ × ℕ × ℕ) × List ℕ × List ℕ where
  toFun A := (A.trans, A.init, A.final)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Aut := Primcodable.ofEquiv _ Aut.equivTuple

/-- NFA acceptance of a finite word `w` (a run `ρ` is only looked at up to `w.length`). -/
def Aut.Accepts (A : Aut) (w : List ℕ) : Prop :=
  ∃ ρ : ℕ → ℕ, ρ 0 ∈ A.init ∧ (∀ i (hi : i < w.length), (ρ i, w[i], ρ (i + 1)) ∈ A.trans) ∧
    ρ w.length ∈ A.final

/-- Büchi acceptance of an infinite word `x`: a run from an initial state visiting final states
infinitely often.  The sets accepted are the ω-regular sets. -/
def Aut.BuchiAccepts (A : Aut) (x : ℕ → ℕ) : Prop :=
  ∃ ρ : ℕ → ℕ, ρ 0 ∈ A.init ∧ (∀ i, (ρ i, x i, ρ (i + 1)) ∈ A.trans) ∧
    ∀ N, ∃ i, N ≤ i ∧ ρ i ∈ A.final

/-- Letter-by-letter pairing of two sequences (over `ℕ` or `ℤ`). -/
def pairSeq {M : Type} (y y' : M → ℕ) : M → ℕ := fun i => Nat.pair (y i) (y' i)

/-! ## 3. Automatic equivalence structures (Kuske–Liu–Lohrey) -/

/-- Padded `i`-th letter: the padding symbol ⋄ is `0`, a letter `a` is `a + 1`. -/
def padAt (w : List ℕ) (i : ℕ) : ℕ := if h : i < w.length then w[i] + 1 else 0

/-- KLL's convolution `w ⊗ v` (length `max |w| |v|`, the shorter word padded with ⋄). -/
def conv (w v : List ℕ) : List ℕ :=
  (List.range (max w.length v.length)).map fun i => Nat.pair (padAt w i) (padAt v i)

/-- A presentation of an automatic equivalence structure: an automaton for the domain `D`
and a synchronous two-tape automaton for `E` (reading `w ⊗ v`). -/
structure AESCode where
  dom : Aut
  eqv : Aut

def AESCode.equivPair : AESCode ≃ Aut × Aut where
  toFun e := (e.dom, e.eqv)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable AESCode := Primcodable.ofEquiv _ AESCode.equivPair

def AESCode.D (e : AESCode) : Set (List ℕ) := {w | e.dom.Accepts w}

def AESCode.E (e : AESCode) (w v : List ℕ) : Prop := e.eqv.Accepts (conv w v)

/-- The code really presents an equivalence structure: `E ⊆ D × D` is an equivalence on `D`. -/
def AESCode.IsEquivStructure (e : AESCode) : Prop :=
  (∀ w v, e.E w v → w ∈ e.D ∧ v ∈ e.D) ∧ (∀ w ∈ e.D, e.E w w) ∧
    (∀ w v, e.E w v → e.E v w) ∧ (∀ u v w, e.E u v → e.E v w → e.E u w)

/-- The properties of the hard instances that the entry uses ("Properties we need", (a),(b)):
an equivalence structure in which equivalent words have equal length.
(Equal length forces every class to be finite, since `D` is over a finite alphabet.) -/
def AESCode.Nice (e : AESCode) : Prop :=
  e.IsEquivStructure ∧ ∀ w v, e.E w v → w.length = v.length

/-- Isomorphism of the presented structure `(D, E)` with an abstract structure `(α, r)`. -/
def AESCode.IsoTo (e : AESCode) {α : Type} (r : α → α → Prop) : Prop :=
  ∃ f : e.D ≃ α, ∀ w v : e.D, e.E w v ↔ r (f w) (f v)

/-- Isomorphism of two presented structures. -/
def AESCode.Iso (e e' : AESCode) : Prop :=
  ∃ f : e.D ≃ e'.D, ∀ w v : e.D, e.E w v ↔ e'.E (f w) (f v)

/-- KLL's injective function `C(x,y) = (x+y)² + 3x + y`. -/
def cantorC (x y : ℕ) : ℕ := (x + y) ^ 2 + 3 * x + y

/-- KLL's `E_Good`: ℵ₀ classes of each size `C(y,z)` with `y ≠ z` in `ℕ₊`, and no others.
An element `(m, y, z, j)` is the `j`-th element of the `m`-th class of size `C(y,z)`. -/
def EGood : Type :=
  {t : ℕ × ℕ × ℕ × ℕ // 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.2 < cantorC t.2.1 t.2.2.1}

def EGoodRel (a b : EGood) : Prop :=
  a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧ a.1.2.2.1 = b.1.2.2.1

/-- **Hypothesis 1 (Kuske–Liu–Lohrey, Prop. P-equiv and its proof, with Matiyasevich).**
Isomorphism with `E_Good` is Π⁰₁-hard, via reductions whose outputs are all `Nice`
(equivalence structures in which equivalent words have equal length). -/
def KLL_Hypothesis : Prop :=
  ∀ p : ℕ → Prop, Pi01 p →
    ∃ f : ℕ → AESCode, Computable f ∧ ∀ n, (f n).Nice ∧ (p n ↔ (f n).IsoTo EGoodRel)

/-! ## 4. Compact automatic spaces (Kopra–Salo, Section "Automatic spaces") -/

/-- A pair of Büchi automata: `Y` for a set of sequences, `Z` for a relation (read on pairs). -/
structure CASCode where
  Y : Aut
  Z : Aut

def CASCode.equivPair : CASCode ≃ Aut × Aut where
  toFun c := (c.Y, c.Z)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable CASCode := Primcodable.ofEquiv _ CASCode.equivPair

def CASCode.carrier (c : CASCode) : Set (ℕ → ℕ) := {y | c.Y.BuchiAccepts y}

def CASCode.rel (c : CASCode) (y y' : ℕ → ℕ) : Prop := c.Z.BuchiAccepts (pairSeq y y')

/-- A valid code of a compact automatic space: `Y` closed, `Z ⊆ Y²` a closed equivalence
relation on `Y` (topology: product topology on `ℕ → ℕ`, ℕ discrete). Since a Büchi automaton
uses finitely many letters, `Y` lies in `A^ℕ` for a finite alphabet `A` and is then compact. -/
def CASCode.Valid (c : CASCode) : Prop :=
  IsClosed c.carrier ∧ IsClosed {p : (ℕ → ℕ) × (ℕ → ℕ) | c.rel p.1 p.2} ∧
    (∀ y y', c.rel y y' → y ∈ c.carrier ∧ y' ∈ c.carrier) ∧
    (∀ y ∈ c.carrier, c.rel y y) ∧ (∀ y y', c.rel y y' → c.rel y' y) ∧
    (∀ y y' y'', c.rel y y' → c.rel y' y'' → c.rel y y'')

/-- The space `Y/Z` (quotient topology of the subspace topology). -/
def CASCode.Space (c : CASCode) : Type := Quot fun a b : c.carrier => c.rel a b

instance (c : CASCode) : TopologicalSpace c.Space := by unfold CASCode.Space; infer_instance

/-! ## 5. Sofic/sofic systems (Kopra–Salo) -/

/-- A sofic shift presented by a finite labelled graph: edges `(source, label, target)`. -/
structure SofCode where
  edges : List (ℕ × ℕ × ℕ)

def SofCode.equivList : SofCode ≃ List (ℕ × ℕ × ℕ) where
  toFun G := G.edges
  invFun l := ⟨l⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable SofCode := Primcodable.ofEquiv _ SofCode.equivList

/-- The two-sided sofic shift: labels of bi-infinite paths. -/
def SofCode.shiftZ (G : SofCode) : Set (ℤ → ℕ) :=
  {x | ∃ ρ : ℤ → ℕ, ∀ i, (ρ i, x i, ρ (i + 1)) ∈ G.edges}

/-- The one-sided sofic shift: labels of right-infinite paths. -/
def SofCode.shiftN (G : SofCode) : Set (ℕ → ℕ) :=
  {x | ∃ ρ : ℕ → ℕ, ∀ i, (ρ i, x i, ρ (i + 1)) ∈ G.edges}

/-- A presentation of a sofic/sofic system: sofic shifts `Y ⊆ Σ^M`, `Z ⊆ (Σ²)^M`. -/
structure SSCode where
  Y : SofCode
  Z : SofCode

def SSCode.equivPair : SSCode ≃ SofCode × SofCode where
  toFun c := (c.Y, c.Z)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable SSCode := Primcodable.ofEquiv _ SSCode.equivPair

def SSCode.relZ (c : SSCode) (y y' : ℤ → ℕ) : Prop := pairSeq y y' ∈ c.Z.shiftZ
def SSCode.relN (c : SSCode) (y y' : ℕ → ℕ) : Prop := pairSeq y y' ∈ c.Z.shiftN

/-- `Z ∩ Y²` is an equivalence relation on `Y` (it is automatically closed). -/
def SSCode.ValidZ (c : SSCode) : Prop :=
  (∀ y ∈ c.Y.shiftZ, c.relZ y y) ∧
    (∀ y ∈ c.Y.shiftZ, ∀ y' ∈ c.Y.shiftZ, c.relZ y y' → c.relZ y' y) ∧
    (∀ y ∈ c.Y.shiftZ, ∀ y' ∈ c.Y.shiftZ, ∀ y'' ∈ c.Y.shiftZ,
      c.relZ y y' → c.relZ y' y'' → c.relZ y y'')

def SSCode.ValidN (c : SSCode) : Prop :=
  (∀ y ∈ c.Y.shiftN, c.relN y y) ∧
    (∀ y ∈ c.Y.shiftN, ∀ y' ∈ c.Y.shiftN, c.relN y y' → c.relN y' y) ∧
    (∀ y ∈ c.Y.shiftN, ∀ y' ∈ c.Y.shiftN, ∀ y'' ∈ c.Y.shiftN,
      c.relN y y' → c.relN y' y'' → c.relN y y'')

/-- The underlying space `Y/Z` of the system. -/
def SSCode.SpaceZ (c : SSCode) : Type := Quot fun a b : c.Y.shiftZ => c.relZ a b
def SSCode.SpaceN (c : SSCode) : Type := Quot fun a b : c.Y.shiftN => c.relN a b

instance (c : SSCode) : TopologicalSpace c.SpaceZ := by unfold SSCode.SpaceZ; infer_instance
instance (c : SSCode) : TopologicalSpace c.SpaceN := by unfold SSCode.SpaceN; infer_instance

/-- The shift `(σ y)_i = y_{i+1}`. -/
def shiftSeqZ (y : ℤ → ℕ) : ℤ → ℕ := fun i => y (i + 1)
def shiftSeqN (y : ℕ → ℕ) : ℕ → ℕ := fun i => y (i + 1)

theorem SofCode.shiftZ_shift (G : SofCode) {y : ℤ → ℕ} (h : y ∈ G.shiftZ) :
    shiftSeqZ y ∈ G.shiftZ := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨fun i => ρ (i + 1), fun i => by simpa [shiftSeqZ, add_right_comm] using hρ (i + 1)⟩

theorem SofCode.shiftN_shift (G : SofCode) {y : ℕ → ℕ} (h : y ∈ G.shiftN) :
    shiftSeqN y ∈ G.shiftN := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨fun i => ρ (i + 1), fun i => by simpa [shiftSeqN] using hρ (i + 1)⟩

/-- The action of the generator on `Y/Z`: `σ[y] = [σ y]`. -/
def SSCode.sysZ (c : SSCode) : c.SpaceZ → c.SpaceZ :=
  Quot.map (fun y => ⟨shiftSeqZ y.1, c.Y.shiftZ_shift y.2⟩)
    (fun _ _ h => c.Z.shiftZ_shift h)

def SSCode.sysN (c : SSCode) : c.SpaceN → c.SpaceN :=
  Quot.map (fun y => ⟨shiftSeqN y.1, c.Y.shiftN_shift y.2⟩)
    (fun _ _ h => c.Z.shiftN_shift h)

/-- Topological conjugacy of two systems (a homeomorphism commuting with the generators). -/
def Conj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → X) (g : Y → Y) : Prop :=
  ∃ h : X ≃ₜ Y, ∀ x, h (f x) = g (h x)

/-! ## 6. Carousels (Kopra–Salo): `↔X = (X × ℤ) ∪ {∞}`, `→X = (X × ℕ) ∪ {∞}` -/

/-- `s(x, n) = (x, n - 1)`, `s(∞) = ∞`, on the one-point compactification of `X × ℤ`. -/
def carZ (X : Type) : OnePoint (X × ℤ) → OnePoint (X × ℤ)
  | none => none
  | some (x, n) => some (x, n - 1)

/-- `s(x, n+1) = (x, n)`, `s(x, 0) = ∞`, `s(∞) = ∞`, on the one-point compactification of `X × ℕ`. -/
def carN (X : Type) : OnePoint (X × ℕ) → OnePoint (X × ℕ)
  | none => none
  | some (_, 0) => none
  | some (x, n + 1) => some (x, n)

/-- **Hypothesis 2 (Kopra–Salo, Theorem "leftrightsystem", effective form), M = ℤ.**
From a code of a compact automatic space `X` one computes a sofic/sofic presentation of the
ℤ-system `(↔X, ↔s)`. -/
def KS_Hypothesis_Z : Prop :=
  ∃ g : CASCode → SSCode, Computable g ∧
    ∀ c : CASCode, c.Valid → (g c).ValidZ ∧ Conj (g c).sysZ (carZ c.Space)

/-- **Hypothesis 2' (same theorem), M = ℕ.** -/
def KS_Hypothesis_N : Prop :=
  ∃ g : CASCode → SSCode, Computable g ∧
    ∀ c : CASCode, c.Valid → (g c).ValidN ∧ Conj (g c).sysN (carN c.Space)

/-! ## 7. Statements proved from the entry -/

/-- Π⁰₁-hard sets are not semidecidable. -/
theorem not_sigma01_of_pi01Hard {α : Type} [Primcodable α] {p : α → Prop} (h : Pi01Hard p) :
    ¬ Sigma01 p := sorry

/-- **Lemma 1 (ℤ).** Carousels are conjugate iff the spaces are homeomorphic. -/
theorem carousel_Z_iff (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    Conj (carZ A) (carZ B) ↔ Nonempty (A ≃ₜ B) := sorry

/-- **Lemma 1 (ℕ).** -/
theorem carousel_N_iff (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    Conj (carN A) (carN B) ↔ Nonempty (A ≃ₜ B) := sorry

/-- **Section "From equivalence structures to compact automatic spaces" + Lemma 2.**
There is a computable map `A` (the star space `E ↦ A_E`) sending every `Nice` presentation to a
valid compact automatic space, such that for Nice `e, e'`: `A_e ≅ A_e'` iff `e ≅ e'`. -/
theorem starSpace_reduction :
    ∃ A : AESCode → CASCode, Computable A ∧ (∀ e, e.Nice → (A e).Valid) ∧
      ∀ e e', e.Nice → e'.Nice → (Nonempty ((A e).Space ≃ₜ (A e').Space) ↔ e.Iso e') := sorry

/-- Presentations conjugate to a fixed `S₀`, and the conjugacy problem itself (M = ℤ). -/
def ConjToZ (S₀ c : SSCode) : Prop := c.ValidZ ∧ Conj c.sysZ S₀.sysZ
def ConjPairZ (p : SSCode × SSCode) : Prop := p.1.ValidZ ∧ p.2.ValidZ ∧ Conj p.1.sysZ p.2.sysZ

def ConjToN (S₀ c : SSCode) : Prop := c.ValidN ∧ Conj c.sysN S₀.sysN
def ConjPairN (p : SSCode × SSCode) : Prop := p.1.ValidN ∧ p.2.ValidN ∧ Conj p.1.sysN p.2.sysN

/-- **Theorem 1, M = ℤ** (conditional on the two cited theorems). -/
theorem main_Z (hKLL : KLL_Hypothesis) (hKS : KS_Hypothesis_Z) :
    ∃ S₀ : SSCode, S₀.ValidZ ∧ Pi01Hard (ConjToZ S₀) ∧ ¬ Sigma01 (ConjToZ S₀) ∧
      ¬ Sigma01 ConjPairZ := sorry

/-- **Theorem 1, M = ℕ.** -/
theorem main_N (hKLL : KLL_Hypothesis) (hKS : KS_Hypothesis_N) :
    ∃ S₀ : SSCode, S₀.ValidN ∧ Pi01Hard (ConjToN S₀) ∧ ¬ Sigma01 (ConjToN S₀) ∧
      ¬ Sigma01 ConjPairN := sorry

end SoficSofic
