/- Binary expansions: r(x) = Σ x_i 2^{-i-1}, and the automata `ReqAut`, `HalfAut`. -/
import SoficSofic.StarCons

namespace SoficSofic
namespace Star

open Real

/-- The digits of `x` (only meaningful for binary `x`). -/
def digit (x : ℕ → ℕ) : ℕ → Fin 2 := fun i => if x i = 1 then 1 else 0

/-- `r(x) = Σ x_i 2^{-i-1}` (Mathlib's `Real.ofDigits` in base 2). -/
noncomputable def rr (x : ℕ → ℕ) : ℝ := ofDigits (digit x)

lemma continuous_digit : Continuous digit := by
  apply continuous_pi; intro i
  exact (continuous_of_discreteTopology (f := fun n : ℕ => if n = 1 then (1 : Fin 2) else 0)).comp
    (continuous_apply i)

lemma continuous_rr : Continuous rr := continuous_ofDigits.comp continuous_digit

lemma rr_mem (x : ℕ → ℕ) : rr x ∈ Set.Icc (0 : ℝ) 1 := ⟨ofDigits_nonneg _, ofDigits_le_one _⟩

lemma bin_iff {x : ℕ → ℕ} : Bin x ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  simp [Bin]

lemma rr_surj {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ x, Bin x ∧ rr x = t := by
  obtain ⟨d, -, hd⟩ := ofDigits_SurjOn (b := 2) (by norm_num) ht
  refine ⟨fun i => (d i : ℕ), bin_iff.2 fun i => by omega, ?_⟩
  rw [← hd]; unfold rr; congr 1; funext i
  simp only [digit]
  have : ∀ a : Fin 2, (if (a : ℕ) = 1 then (1 : Fin 2) else 0) = a := by decide
  exact this _

lemma ofDigits_eq_zero {d : ℕ → Fin 2} (h : ofDigits d = 0) : ∀ i, d i = 0 := by
  intro i
  by_contra hne
  have h1 : d i = 1 := by
    have : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
    exact this _ hne
  have hle := (summable_ofDigitsTerm (digits := d)).le_tsum i (fun j _ => ofDigitsTerm_nonneg)
  have h2 : ofDigitsTerm d i ≤ 0 := by rw [← h]; exact hle
  simp only [ofDigitsTerm, h1] at h2
  simp at h2
  have : (0 : ℝ) < 2 ^ (i + 1) := by positivity
  linarith

lemma ofDigits_zero : ofDigits (fun _ : ℕ => (0 : Fin 2)) = 0 := by
  simp [ofDigits, ofDigitsTerm]

lemma ofDigits_one : ofDigits (fun _ : ℕ => (1 : Fin 2)) = 1 :=
  ofDigits_const_last_eq_one 1

lemma ofDigits_add_compl (d : ℕ → Fin 2) : ofDigits d + ofDigits (fun i => 1 - d i) = 1 := by
  rw [← ofDigits_one]
  simp only [ofDigits]
  rw [← Summable.tsum_add summable_ofDigitsTerm summable_ofDigitsTerm]
  congr 1; funext i
  simp only [ofDigitsTerm]
  rcases Fin.exists_fin_two.1 ⟨d i, rfl⟩ with h | h <;> rw [h] <;> norm_num

lemma ofDigits_eq_one {d : ℕ → Fin 2} (h : ofDigits d = 1) : ∀ i, d i = 1 := by
  intro i
  have h2 := ofDigits_add_compl d
  rw [h] at h2
  have := ofDigits_eq_zero (d := fun i => 1 - d i) (by linarith) i
  rcases Fin.exists_fin_two.1 ⟨d i, rfl⟩ with h' | h' <;> rw [h'] at this ⊢ <;> simp_all

lemma ofDigits_cons (d : ℕ → Fin 2) :
    ofDigits d = (d 0 : ℝ) / 2 + ofDigits (fun i => d (i + 1)) / 2 := by
  rw [ofDigits_eq_sum_add_ofDigits d 1]
  simp [ofDigitsTerm]; ring

lemma ofDigits_shift (d : ℕ → Fin 2) (n : ℕ) :
    ofDigits d = (∑ i ∈ Finset.range n, ofDigitsTerm d i) +
      ((2 : ℝ) ^ n)⁻¹ * ofDigits (fun i => d (i + n)) := by
  simpa using ofDigits_eq_sum_add_ofDigits d n

/-- Combinatorial form of `r(x) = r(x')`. -/
def ReqC (x x' : ℕ → ℕ) : Prop :=
  x = x' ∨ ∃ n, (∀ i < n, x i = x' i) ∧
    ((x n = 0 ∧ x' n = 1 ∧ ∀ i, n < i → x i = 1 ∧ x' i = 0) ∨
     (x n = 1 ∧ x' n = 0 ∧ ∀ i, n < i → x i = 0 ∧ x' i = 1))

lemma digit_eq {x : ℕ → ℕ} (hx : Bin x) (i : ℕ) : ((digit x i : ℕ)) = x i := by
  rcases bin_iff.1 hx i with h | h <;> simp [digit, h]

lemma digit_inj {x x' : ℕ → ℕ} (hx : Bin x) (hx' : Bin x') {i : ℕ} :
    digit x i = digit x' i ↔ x i = x' i := by
  rw [← digit_eq hx i, ← digit_eq hx' i, Fin.val_inj]

/-- key lemma for the shifted sequences (first difference at 0) -/
lemma rr_first_diff {d d' : ℕ → Fin 2} (h0 : d 0 = 0) (h0' : d' 0 = 1)
    (h : ofDigits d = ofDigits d') : (∀ i, 0 < i → d i = 1 ∧ d' i = 0) := by
  rw [ofDigits_cons d, ofDigits_cons d', h0, h0'] at h
  have hR := ofDigits_le_one (fun i => d (i + 1))
  have hR' := ofDigits_nonneg (fun i => d' (i + 1))
  have e1 : ofDigits (fun i => d (i + 1)) = 1 := by simp at h; linarith
  have e2 : ofDigits (fun i => d' (i + 1)) = 0 := by simp at h; linarith
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact ⟨ofDigits_eq_one e1 j, ofDigits_eq_zero e2 j⟩

theorem rr_eq_iff {x x' : ℕ → ℕ} (hx : Bin x) (hx' : Bin x') : rr x = rr x' ↔ ReqC x x' := by
  constructor
  · intro h
    by_cases hxx : x = x'
    · exact Or.inl hxx
    right
    have hex : ∃ n, x n ≠ x' n := by
      by_contra hc; push Not at hc; exact hxx (funext hc)
    classical
    let n := Nat.find hex
    have hn : x n ≠ x' n := Nat.find_spec hex
    have hlt : ∀ i < n, x i = x' i := fun i hi => by
      have := Nat.find_min hex hi; push Not at this; exact this
    refine ⟨n, hlt, ?_⟩
    have hpre : ∑ i ∈ Finset.range n, ofDigitsTerm (digit x) i =
        ∑ i ∈ Finset.range n, ofDigitsTerm (digit x') i :=
      Finset.sum_congr rfl fun i hi => by
        simp only [ofDigitsTerm, (digit_inj hx hx').2 (hlt i (Finset.mem_range.1 hi))]
    have hsh : ofDigits (fun i => digit x (i + n)) = ofDigits (fun i => digit x' (i + n)) := by
      have := h; unfold rr at this
      rw [ofDigits_shift _ n, ofDigits_shift (digit x') n, hpre] at this
      have h2 : ((2 : ℝ) ^ n)⁻¹ ≠ 0 := by positivity
      exact mul_left_cancel₀ h2 (add_left_cancel this)
    rcases bin_iff.1 hx n with hxn | hxn
    · have hx'n : x' n = 1 := by rcases bin_iff.1 hx' n with h | h <;> omega
      left
      refine ⟨hxn, hx'n, fun i hi => ?_⟩
      have := rr_first_diff (d := fun i => digit x (i + n)) (d' := fun i => digit x' (i + n))
        (by simp [digit, hxn]) (by simp [digit, hx'n]) hsh (i - n) (by omega)
      simp only [show i - n + n = i by omega] at this
      rw [← digit_eq hx i, ← digit_eq hx' i, this.1, this.2]; simp
    · have hx'n : x' n = 0 := by rcases bin_iff.1 hx' n with h | h <;> omega
      right
      refine ⟨hxn, hx'n, fun i hi => ?_⟩
      have := rr_first_diff (d := fun i => digit x' (i + n)) (d' := fun i => digit x (i + n))
        (by simp [digit, hx'n]) (by simp [digit, hxn]) hsh.symm (i - n) (by omega)
      simp only [show i - n + n = i by omega] at this
      rw [← digit_eq hx i, ← digit_eq hx' i, this.1, this.2]; simp
  · rintro (rfl | ⟨n, hlt, h⟩)
    · rfl
    have hpre : ∑ i ∈ Finset.range n, ofDigitsTerm (digit x) i =
        ∑ i ∈ Finset.range n, ofDigitsTerm (digit x') i :=
      Finset.sum_congr rfl fun i hi => by
        simp only [ofDigitsTerm, (digit_inj hx hx').2 (hlt i (Finset.mem_range.1 hi))]
    unfold rr
    rw [ofDigits_shift _ n, ofDigits_shift (digit x') n, hpre]
    congr 2
    rw [ofDigits_cons, ofDigits_cons (fun i => digit x' (i + n))]
    have key : ∀ (a b : ℕ → ℕ), a n = 0 → b n = 1 → (∀ i, n < i → a i = 1 ∧ b i = 0) →
        (digit a (0 + n) : ℝ) / 2 + ofDigits (fun i => digit a (i + 1 + n)) / 2 =
        (digit b (0 + n) : ℝ) / 2 + ofDigits (fun i => digit b (i + 1 + n)) / 2 := by
      intro a b ha hb hab
      have e1 : (fun i => digit a (i + 1 + n)) = fun _ => (1 : Fin 2) := by
        funext i; simp [digit, (hab (i + 1 + n) (by omega)).1]
      have e2 : (fun i => digit b (i + 1 + n)) = fun _ => (0 : Fin 2) := by
        funext i; simp [digit, (hab (i + 1 + n) (by omega)).2]
      rw [e1, e2, ofDigits_one, ofDigits_zero]
      simp [digit, ha, hb]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact key x x' h1 h2 h3
    · exact (key x' x h2 h1 (fun i hi => (h3 i hi).symm)).symm

/-! ### The automaton `ReqAut` -/

lemma reqAut_trans {p a b q : ℕ} :
    (p, Nat.pair a b, q) ∈ ReqAut.trans ↔
      (p = 0 ∧ a = 0 ∧ b = 0 ∧ q = 0) ∨ (p = 0 ∧ a = 1 ∧ b = 1 ∧ q = 0) ∨
      (p = 0 ∧ a = 0 ∧ b = 1 ∧ q = 1) ∨ (p = 0 ∧ a = 1 ∧ b = 0 ∧ q = 2) ∨
      (p = 1 ∧ a = 1 ∧ b = 0 ∧ q = 1) ∨ (p = 2 ∧ a = 0 ∧ b = 1 ∧ q = 2) := by
  simp only [ReqAut, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
    Nat.pair_eq_pair, or_false, and_assoc]

theorem reqRel_iff {x x' : ℕ → ℕ} : ReqRel x x' ↔ Bin x ∧ Bin x' ∧ ReqC x x' := by
  unfold ReqRel Aut.BuchiAccepts pairSeq
  constructor
  · rintro ⟨ρ, h0, hρ, -⟩
    have h0' : ρ 0 = 0 := by simpa [ReqAut] using h0
    have ht := fun i => reqAut_trans.1 (hρ i)
    have hbx : Bin x := bin_iff.2 fun i => by rcases ht i with h|h|h|h|h|h <;> omega
    have hbx' : Bin x' := bin_iff.2 fun i => by rcases ht i with h|h|h|h|h|h <;> omega
    refine ⟨hbx, hbx', ?_⟩
    by_cases hall : ∀ i, ρ i = 0
    · left; funext i
      have := ht i; rw [hall i, hall (i + 1)] at this
      rcases this with h|h|h|h|h|h <;> omega
    right
    push Not at hall
    classical
    let m := Nat.find hall
    have hm : ρ m ≠ 0 := Nat.find_spec hall
    have hlt : ∀ i < m, ρ i = 0 := fun i hi => by
      have := Nat.find_min hall hi; push Not at this; exact this
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by
      have : m ≠ 0 := fun h => hm (h ▸ h0'); omega⟩
    have hρn : ρ n = 0 := hlt n (by omega)
    have hpre : ∀ i < n, x i = x' i := fun i hi => by
      have := ht i; rw [hlt i (by omega), hlt (i + 1) (by omega)] at this
      rcases this with h|h|h|h|h|h <;> omega
    refine ⟨n, hpre, ?_⟩
    have hstay : ∀ j, ρ (n + 1 + j) = ρ (n + 1) := by
      intro j; induction j with
      | zero => rfl
      | succ j ih =>
        have := ht (n + 1 + j)
        rw [ih] at this
        have hne : ρ (n + 1) ≠ 0 := hn ▸ hm
        rw [show n + 1 + j + 1 = n + 1 + (j + 1) by omega] at this
        rcases this with h|h|h|h|h|h <;> omega
    have hne : ρ (n + 1) ≠ 0 := hn ▸ hm
    have hn' := ht n
    rw [hρn] at hn'
    rcases hn' with h|h|h|h|h|h
    · omega
    · omega
    · left
      refine ⟨h.2.1, h.2.2.1, fun i hi => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, i = n + 1 + k := ⟨i - n - 1, by omega⟩
      have := ht (n + 1 + k)
      rw [hstay, show n + 1 + k + 1 = n + 1 + (k + 1) by omega, hstay, h.2.2.2] at this
      rcases this with h'|h'|h'|h'|h'|h' <;> omega
    · right
      refine ⟨h.2.1, h.2.2.1, fun i hi => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, i = n + 1 + k := ⟨i - n - 1, by omega⟩
      have := ht (n + 1 + k)
      rw [hstay, show n + 1 + k + 1 = n + 1 + (k + 1) by omega, hstay, h.2.2.2] at this
      rcases this with h'|h'|h'|h'|h'|h' <;> omega
    · omega
    · omega
  · rintro ⟨hbx, hbx', hr⟩
    rcases hr with rfl | ⟨n, hpre, h⟩
    · refine ⟨fun _ => 0, by simp [ReqAut], fun i => reqAut_trans.2 ?_, fun N => ⟨N, le_rfl, by simp [ReqAut]⟩⟩
      rcases bin_iff.1 hbx i with h | h <;> simp [h]
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine ⟨fun i => if i ≤ n then 0 else 1, by simp [ReqAut], fun i => reqAut_trans.2 ?_,
          fun N => ⟨N, le_rfl, by simp only [ReqAut]; split_ifs <;> simp⟩⟩
        rcases Nat.lt_trichotomy i n with hi | rfl | hi
        · have := hpre i hi
          rcases bin_iff.1 hbx i with h | h <;> simp [h, ← this, hi.le, show i + 1 ≤ n by omega]
        · simp [h1, h2]
        · have := h3 i hi; simp [this, show ¬ i ≤ n by omega, show ¬ i + 1 ≤ n by omega]
      · refine ⟨fun i => if i ≤ n then 0 else 2, by simp [ReqAut], fun i => reqAut_trans.2 ?_,
          fun N => ⟨N, le_rfl, by simp only [ReqAut]; split_ifs <;> simp⟩⟩
        rcases Nat.lt_trichotomy i n with hi | rfl | hi
        · have := hpre i hi
          rcases bin_iff.1 hbx i with h | h <;> simp [h, ← this, hi.le, show i + 1 ≤ n by omega]
        · simp [h1, h2]
        · have := h3 i hi; simp [this, show ¬ i ≤ n by omega, show ¬ i + 1 ≤ n by omega]

theorem reqRel_iff_rr {x x' : ℕ → ℕ} : ReqRel x x' ↔ Bin x ∧ Bin x' ∧ rr x = rr x' := by
  rw [reqRel_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (rr_eq_iff h1 h2).2 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (rr_eq_iff h1 h2).1 h3⟩

/-! ### The automaton `HalfAut` -/

/-- the two binary expansions of 1/2 -/
def half1 : ℕ → ℕ := fun i => if i = 0 then 1 else 0
def half0 : ℕ → ℕ := fun i => if i = 0 then 0 else 1

lemma bin_half1 : Bin half1 := bin_iff.2 fun i => by unfold half1; split_ifs <;> simp
lemma bin_half0 : Bin half0 := bin_iff.2 fun i => by unfold half0; split_ifs <;> simp

lemma rr_half1 : rr half1 = 1 / 2 := by
  unfold rr
  rw [ofDigits_cons]
  have : (fun i => digit half1 (i + 1)) = fun _ => (0 : Fin 2) := by
    funext i; simp [digit, half1]
  rw [this, ofDigits_zero]; simp [digit, half1]

lemma rr_eq_half_iff {x : ℕ → ℕ} (hx : Bin x) : rr x = 1 / 2 ↔ x = half1 ∨ x = half0 := by
  rw [← rr_half1, rr_eq_iff hx bin_half1]
  constructor
  · rintro (h | ⟨n, hpre, h⟩)
    · exact Or.inl h
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hn : n = 0 := by by_contra hn; simp [half1, hn] at h2
        subst hn
        right; funext i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [h1, half0]
        · simp [(h3 i hi).1, half0, hi.ne']
      · exfalso
        have := (h3 (n + 1) (by omega)).2
        simp [half1] at this
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right; refine ⟨0, by simp, Or.inl ⟨by simp [half0], by simp [half1], fun i hi => ?_⟩⟩
      simp [half0, half1, hi.ne']

lemma halfAut_trans {p a b q : ℕ} :
    (p, Nat.pair a b, q) ∈ HalfAut.trans ↔
      (p = 0 ∧ a = 0 ∧ b = 0 ∧ q = 1) ∨ (p = 0 ∧ a = 0 ∧ b = 1 ∧ q = 2) ∨
      (p = 0 ∧ a = 1 ∧ b = 0 ∧ q = 3) ∨ (p = 0 ∧ a = 1 ∧ b = 1 ∧ q = 4) ∨
      (p = 1 ∧ a = 1 ∧ b = 1 ∧ q = 1) ∨ (p = 2 ∧ a = 1 ∧ b = 0 ∧ q = 2) ∨
      (p = 3 ∧ a = 0 ∧ b = 1 ∧ q = 3) ∨ (p = 4 ∧ a = 0 ∧ b = 0 ∧ q = 4) := by
  simp only [HalfAut, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
    Nat.pair_eq_pair, or_false, and_assoc]

lemma half_cases {x : ℕ → ℕ} : (x = half1 ∨ x = half0) ↔
    (∀ i, 0 < i → x i = 1 - x 0) ∧ (x 0 = 0 ∨ x 0 = 1) := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨fun i hi => by simp [half1, hi.ne'], Or.inr rfl⟩
    · exact ⟨fun i hi => by simp [half0, hi.ne'], Or.inl rfl⟩
  · rintro ⟨h, h0 | h0⟩
    · right; funext i; rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [half0, h0]
      · simp [half0, hi.ne', h i hi, h0]
    · left; funext i; rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [half1, h0]
      · simp [half1, hi.ne', h i hi, h0]

theorem halfRel_iff {x x' : ℕ → ℕ} :
    HalfRel x x' ↔ (x = half1 ∨ x = half0) ∧ (x' = half1 ∨ x' = half0) := by
  rw [half_cases, half_cases]
  unfold HalfRel Aut.BuchiAccepts pairSeq
  constructor
  · rintro ⟨ρ, h0, hρ, -⟩
    have h0' : ρ 0 = 0 := by simpa [HalfAut] using h0
    have ht := fun i => halfAut_trans.1 (hρ i)
    have hstay : ∀ j, ρ (1 + j) = ρ 1 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih =>
        have := ht (1 + j)
        have h1 := ht 0
        simp only [zero_add] at h1
        rw [h0'] at h1
        rw [ih, show 1 + j + 1 = 1 + (j + 1) by omega] at this
        rcases h1 with h|h|h|h|h|h|h|h <;> rcases this with h'|h'|h'|h'|h'|h'|h'|h' <;> omega
    have h1 := ht 0
    simp only [zero_add] at h1
    rw [h0'] at h1
    have hi : ∀ i, 0 < i → x i = 1 - x 0 ∧ x' i = 1 - x' 0 := by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, i = 1 + k := ⟨i - 1, by omega⟩
      have := ht (1 + k)
      rw [hstay, show 1 + k + 1 = 1 + (k + 1) by omega, hstay] at this
      rcases h1 with h|h|h|h|h|h|h|h <;> rcases this with h'|h'|h'|h'|h'|h'|h'|h' <;> omega
    refine ⟨⟨fun i h => (hi i h).1, ?_⟩, ⟨fun i h => (hi i h).2, ?_⟩⟩ <;>
      rcases h1 with h|h|h|h|h|h|h|h <;> omega
  · rintro ⟨⟨hx, hx0⟩, ⟨hx', hx'0⟩⟩
    refine ⟨fun i => if i = 0 then 0 else 1 + 2 * x 0 + x' 0, by simp [HalfAut],
      fun i => halfAut_trans.2 ?_, fun N => ⟨N + 1, by omega, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [if_true, show (0 : ℕ) + 1 ≠ 0 by omega, if_false]
        rcases hx0 with h | h <;> rcases hx'0 with h' | h' <;> simp [h, h']
      · simp only [hi.ne', if_false, show i + 1 ≠ 0 by omega, hx i hi, hx' i hi]
        rcases hx0 with h | h <;> rcases hx'0 with h' | h' <;> simp [h, h']
    · simp only [HalfAut, show N + 1 ≠ 0 by omega, if_false]
      rcases hx0 with h | h <;> rcases hx'0 with h' | h' <;> simp [h, h']

theorem halfRel_iff_rr {x x' : ℕ → ℕ} :
    HalfRel x x' ↔ Bin x ∧ Bin x' ∧ rr x = 1 / 2 ∧ rr x' = 1 / 2 := by
  rw [halfRel_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have b1 : Bin x := by rcases h1 with rfl | rfl; exacts [bin_half1, bin_half0]
    have b2 : Bin x' := by rcases h2 with rfl | rfl; exacts [bin_half1, bin_half0]
    exact ⟨b1, b2, (rr_eq_half_iff b1).2 h1, (rr_eq_half_iff b2).2 h2⟩
  · rintro ⟨b1, b2, h1, h2⟩
    exact ⟨(rr_eq_half_iff b1).1 h1, (rr_eq_half_iff b2).1 h2⟩

end Star
end SoficSofic
