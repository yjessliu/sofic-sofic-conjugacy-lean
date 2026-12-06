/- A homeomorphism invariant: "removing one point of S leaves N relatively open pieces". -/
import Mathlib

namespace SoficSofic

open Set Topology

/-- `S` minus some point `p ∈ S` is covered by `N` open sets, each meeting `S \ {p}`,
pairwise disjoint on `S \ {p}`. -/
def Cut {X : Type} [TopologicalSpace X] (S : Set X) (N : ℕ) : Prop :=
  ∃ p ∈ S, ∃ U : Fin N → Set X, (∀ j, IsOpen (U j)) ∧ (∀ j, ∃ q ∈ S \ {p}, q ∈ U j) ∧
    (∀ j k, ∀ q ∈ S \ {p}, q ∈ U j → q ∈ U k → j = k) ∧ (∀ q ∈ S \ {p}, ∃ j, q ∈ U j)

lemma cut_of_index {X : Type} [TopologicalSpace X] {S : Set X} {p : X} (hp : p ∈ S)
    {ι : Type} [Finite ι] (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hne : ∀ i, ∃ q ∈ S \ {p}, q ∈ U i) (hdis : ∀ i j, ∀ q ∈ S \ {p}, q ∈ U i → q ∈ U j → i = j)
    (hcov : ∀ q ∈ S \ {p}, ∃ i, q ∈ U i) : Cut S (Nat.card ι) := by
  let eq := Finite.equivFin ι
  refine ⟨p, hp, fun j => U (eq.symm j), fun j => ho _, fun j => hne _, fun j k q hq h1 h2 => ?_,
    fun q hq => ?_⟩
  · exact eq.symm.injective (hdis _ _ q hq h1 h2)
  · obtain ⟨i, hi⟩ := hcov q hq
    exact ⟨eq i, by simpa using hi⟩

lemma cut_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {S : Set X} {N : ℕ} (hc : Cut S N) : Cut (h '' S) N := by
  obtain ⟨p, hp, U, ho, hne, hdis, hcov⟩ := hc
  have hmem : ∀ q, q ∈ h '' S \ {h p} → h.symm q ∈ S \ {p} := by
    rintro q ⟨⟨a, ha, rfl⟩, hq⟩
    simp only [Homeomorph.symm_apply_apply]
    exact ⟨ha, fun h' => hq (by simp [show a = p from h'])⟩
  refine ⟨h p, mem_image_of_mem h hp, fun j => h '' U j, fun j => h.isOpenMap _ (ho j),
    fun j => ?_, fun j k q hq h1 h2 => ?_, fun q hq => ?_⟩
  · obtain ⟨q, hq, hqU⟩ := hne j
    exact ⟨h q, ⟨mem_image_of_mem h hq.1, fun h' => hq.2 (h.injective h')⟩, mem_image_of_mem h hqU⟩
  · have e1 : h.symm q ∈ U j := by
      obtain ⟨a, ha, rfl⟩ := h1; simpa using ha
    have e2 : h.symm q ∈ U k := by
      obtain ⟨a, ha, rfl⟩ := h2; simpa using ha
    exact hdis j k _ (hmem q hq) e1 e2
  · obtain ⟨j, hj⟩ := hcov _ (hmem q hq)
    exact ⟨j, ⟨h.symm q, hj, by simp⟩⟩

/-- Upper bound: if for every point `p ∈ S`, `S \ {p}` is covered by at most `M` preconnected
subsets of `S \ {p}`, then any cut has at most `M` pieces. -/
lemma cut_le {X : Type} [TopologicalSpace X] {S : Set X} {M : ℕ}
    (hcover : ∀ p ∈ S, ∃ (ι : Type) (_ : Finite ι) (K : ι → Set X), Nat.card ι ≤ M ∧
      (∀ i, IsPreconnected (K i)) ∧ (∀ i, K i ⊆ S \ {p}) ∧ (S \ {p} ⊆ ⋃ i, K i))
    {N : ℕ} (hc : Cut S N) : N ≤ M := by
  obtain ⟨p, hp, U, ho, hne, hdis, hcov⟩ := hc
  obtain ⟨ι, _, K, hcard, hK, hKsub, hKcov⟩ := hcover p hp
  choose q hq hqU using hne
  have hqi : ∀ j, ∃ i, q j ∈ K i := fun j => by
    have := hKcov (hq j); simpa using this
  choose i hi using hqi
  have hinj : Function.Injective i := by
    intro j k hjk
    by_contra hne'
    -- K (i j) is preconnected and meets U j and ⋃_{l ≠ j} U l
    have hsub : K (i j) ⊆ U j ∪ ⋃ l ∈ {l | l ≠ j}, U l := by
      intro r hr
      obtain ⟨l, hl⟩ := hcov r (hKsub _ hr)
      by_cases hlj : l = j
      · exact Or.inl (hlj ▸ hl)
      · exact Or.inr (mem_biUnion hlj hl)
    have hk : q k ∈ K (i j) := hjk ▸ hi k
    obtain ⟨r, hrK, hr1, hr2⟩ := hK (i j) (U j) (⋃ l ∈ {l | l ≠ j}, U l) (ho j)
      (isOpen_biUnion fun l _ => ho l) hsub ⟨q j, hi j, hqU j⟩
      ⟨q k, hk, mem_biUnion (Ne.symm hne') (hqU k)⟩
    obtain ⟨l, hl, hrl⟩ := mem_iUnion₂.1 hr2
    exact hl (hdis j l r (hKsub _ hrK) hr1 hrl).symm
  calc N = Nat.card (Fin N) := (Nat.card_eq_fintype_card).trans (Fintype.card_fin N) |>.symm
    _ ≤ Nat.card ι := Nat.card_le_card_of_injective i hinj
    _ ≤ M := hcard

end SoficSofic
