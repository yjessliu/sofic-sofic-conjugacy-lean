/- Sanity checks (non-vacuity of the definitions used in the hypotheses):
   * a concrete `Nice` presentation exists (D = 0*, E = "same length");
   * its star space is a valid compact automatic space;
   * a concrete valid sofic/sofic code exists (M = ℤ and M = ℕ);
   * conjugacy is reflexive. -/
import SoficSofic.Main

namespace SoficSofic

/-- one state, one loop labelled `a` -/
def loop1 (a : ℕ) : Aut := ⟨[(0, a, 0)], [0], [0]⟩

lemma accepts_loop1 (a : ℕ) (w : List ℕ) : (loop1 a).Accepts w ↔ ∀ x ∈ w, x = a := by
  constructor
  · rintro ⟨ρ, -, hρ, -⟩ x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hρ i hi
    simp [loop1] at this
    exact this.2.1
  · intro h
    refine ⟨fun _ => 0, by simp [loop1], fun i hi => ?_, by simp [loop1]⟩
    simp [loop1, h _ (List.getElem_mem hi)]

/-- `D = 0*`, `E = {(w, v) : |w| = |v|}` (on `D`). -/
def exampleAES : AESCode := ⟨loop1 0, loop1 (Nat.pair 1 1)⟩

lemma padAt_eq_one {w : List ℕ} (hw : ∀ a ∈ w, a = 0) {i : ℕ} (hi : i < w.length) :
    padAt w i = 1 := by
  simp [padAt, hi, hw _ (List.getElem_mem hi)]

lemma exampleE (w v : List ℕ) : exampleAES.E w v ↔
    (∀ a ∈ w, a = 0) ∧ (∀ a ∈ v, a = 0) ∧ w.length = v.length := by
  unfold AESCode.E exampleAES
  simp only [accepts_loop1, conv, List.mem_map, List.mem_range]
  constructor
  · intro h
    have key : ∀ i < max w.length v.length, padAt w i = 1 ∧ padAt v i = 1 := by
      intro i hi
      have := h _ ⟨i, hi, rfl⟩
      exact Nat.pair_eq_pair.1 this
    have hw : ∀ i (hi : i < w.length), w[i] = 0 := by
      intro i hi
      have := (key i (by omega)).1
      simpa [padAt, hi] using this
    have hv : ∀ i (hi : i < v.length), v[i] = 0 := by
      intro i hi
      have := (key i (by omega)).2
      simpa [padAt, hi] using this
    refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact hw i hi
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact hv i hi
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · have := (key w.length (by omega)).1; simp [padAt] at this
      · have := (key v.length (by omega)).2; simp [padAt] at this
  · rintro ⟨hw, hv, hl⟩ x ⟨i, hi, rfl⟩
    have hi1 : i < w.length := by omega
    have hi2 : i < v.length := by omega
    rw [padAt_eq_one hw hi1, padAt_eq_one hv hi2]

theorem exampleAES_nice : exampleAES.Nice := by
  have hD : ∀ w, w ∈ exampleAES.D ↔ ∀ a ∈ w, a = 0 := fun w => accepts_loop1 0 w
  refine ⟨⟨fun w v h => ?_, fun w hw => ?_, fun w v h => ?_, fun u v w h1 h2 => ?_⟩,
    fun w v h => ((exampleE w v).1 h).2.2⟩
  · rw [exampleE] at h; exact ⟨(hD w).2 h.1, (hD v).2 h.2.1⟩
  · exact (exampleE w w).2 ⟨(hD w).1 hw, (hD w).1 hw, rfl⟩
  · rw [exampleE] at h ⊢; exact ⟨h.2.1, h.1, h.2.2.symm⟩
  · rw [exampleE] at h1 h2 ⊢; exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

/-- Hence a valid compact automatic space exists (via the star-space construction). -/
example : (Star.star exampleAES).Valid := Star.star_valid exampleAES_nice

/-- A valid sofic/sofic code: `Y = {0^M}`, `Z` = the diagonal letter `(0,0)`. -/
def exampleSS : SSCode := ⟨⟨[(0, 0, 0)]⟩, ⟨[(0, Nat.pair 0 0, 0)]⟩⟩

example : exampleSS.ValidZ := by
  have hY : ∀ y ∈ exampleSS.Y.shiftZ, ∀ i, y i = 0 := by
    rintro y ⟨ρ, hρ⟩ i; have := hρ i; simp [exampleSS] at this; exact this.2.1
  have hZ : ∀ y y', exampleSS.relZ y y' ↔ ∀ i, y i = 0 ∧ y' i = 0 := by
    intro y y'
    constructor
    · rintro ⟨ρ, hρ⟩ i
      have := hρ i
      simp [exampleSS, pairSeq, Nat.pair_eq_pair] at this
      exact this.2.1
    · intro h
      exact ⟨fun _ => 0, fun i => by simp [exampleSS, pairSeq, (h i).1, (h i).2]⟩
  refine ⟨fun y hy => (hZ y y).2 fun i => ⟨hY y hy i, hY y hy i⟩, ?_, ?_⟩
  · intro y _ y' _ h; rw [hZ] at h ⊢; exact fun i => ⟨(h i).2, (h i).1⟩
  · intro y _ y' _ y'' _ h1 h2; rw [hZ] at h1 h2 ⊢; exact fun i => ⟨(h1 i).1, (h2 i).2⟩

example : exampleSS.ValidN := by
  have hY : ∀ y ∈ exampleSS.Y.shiftN, ∀ i, y i = 0 := by
    rintro y ⟨ρ, hρ⟩ i; have := hρ i; simp [exampleSS] at this; exact this.2.1
  have hZ : ∀ y y', exampleSS.relN y y' ↔ ∀ i, y i = 0 ∧ y' i = 0 := by
    intro y y'
    constructor
    · rintro ⟨ρ, hρ⟩ i
      have := hρ i
      simp [exampleSS, pairSeq, Nat.pair_eq_pair] at this
      exact this.2.1
    · intro h
      exact ⟨fun _ => 0, fun i => by simp [exampleSS, pairSeq, (h i).1, (h i).2]⟩
  refine ⟨fun y hy => (hZ y y).2 fun i => ⟨hY y hy i, hY y hy i⟩, ?_, ?_⟩
  · intro y _ y' _ h; rw [hZ] at h ⊢; exact fun i => ⟨(h i).2, (h i).1⟩
  · intro y _ y' _ y'' _ h1 h2; rw [hZ] at h1 h2 ⊢; exact fun i => ⟨(h1 i).1, (h2 i).2⟩

example (c : SSCode) : Conj c.sysZ c.sysZ := conj_refl _

end SoficSofic
