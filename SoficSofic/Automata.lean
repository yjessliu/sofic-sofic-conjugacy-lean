/- Generic automaton combinators (union, relabelling, concatenation, one-state loops)
   and their languages. -/
import SoficSofic.Statement

namespace SoficSofic
set_option linter.deprecated false

/-! ### Tagging states -/

def tagT (k : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (Nat.pair k t.1, t.2.1, Nat.pair k t.2.2)

lemma mem_map_tagT {k p a q : ℕ} {L : List (ℕ × ℕ × ℕ)} :
    (p, a, q) ∈ L.map (tagT k) ↔
      ∃ p' q', p = Nat.pair k p' ∧ q = Nat.pair k q' ∧ (p', a, q') ∈ L := by
  simp only [List.mem_map, tagT, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p', a', q'⟩, h, rfl, rfl, rfl⟩; exact ⟨p', q', rfl, rfl, h⟩
  · rintro ⟨p', q', rfl, rfl, h⟩; exact ⟨⟨p', a, q'⟩, h, rfl, rfl, rfl⟩

lemma tagT_mem {k p a q : ℕ} {L : List (ℕ × ℕ × ℕ)} (h : (p, a, q) ∈ L) :
    (Nat.pair k p, a, Nat.pair k q) ∈ L.map (tagT k) :=
  mem_map_tagT.2 ⟨p, q, rfl, rfl, h⟩

lemma mem_map_tagT_pair {k j p a q : ℕ} {L : List (ℕ × ℕ × ℕ)} :
    (Nat.pair j p, a, Nat.pair j q) ∈ L.map (tagT k) ↔ j = k ∧ (p, a, q) ∈ L := by
  rw [mem_map_tagT]
  constructor
  · rintro ⟨p', q', h1, h2, h⟩
    rw [Nat.pair_eq_pair] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1; obtain ⟨-, rfl⟩ := h2
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨p, q, rfl, rfl, h⟩

lemma tag_of_mem_map_tagT {k p a q : ℕ} {L : List (ℕ × ℕ × ℕ)} (h : (p, a, q) ∈ L.map (tagT k)) :
    p = Nat.pair k (Nat.unpair p).2 ∧ q = Nat.pair k (Nat.unpair q).2 := by
  obtain ⟨p', q', rfl, rfl, -⟩ := mem_map_tagT.1 h
  simp

lemma mem_map_pair {k s : ℕ} {L : List ℕ} : Nat.pair k s ∈ L.map (Nat.pair k) ↔ s ∈ L := by
  simp [Nat.pair_eq_pair]

lemma mem_map_pair' {j k s : ℕ} {L : List ℕ} :
    Nat.pair j s ∈ L.map (Nat.pair k) ↔ j = k ∧ s ∈ L := by
  simp only [List.mem_map, Nat.pair_eq_pair]
  constructor
  · rintro ⟨s', h, rfl, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨s, h, rfl, rfl⟩

/-! ### Union -/

def Aut.union (A B : Aut) : Aut :=
  ⟨A.trans.map (tagT 0) ++ B.trans.map (tagT 1), A.init.map (Nat.pair 0) ++ B.init.map (Nat.pair 1),
    A.final.map (Nat.pair 0) ++ B.final.map (Nat.pair 1)⟩

lemma union_tag_step {A B : Aut} {p a q : ℕ} (h : (p, a, q) ∈ (A.union B).trans) :
    ∃ k, p = Nat.pair k (Nat.unpair p).2 ∧ q = Nat.pair k (Nat.unpair q).2 := by
  rcases List.mem_append.1 h with h | h
  · exact ⟨0, tag_of_mem_map_tagT h⟩
  · exact ⟨1, tag_of_mem_map_tagT h⟩

/-- In a run of a union, the tag is constant. -/
lemma union_run_tag {A B : Aut} {ρ x : ℕ → ℕ} (hρ : ∀ i, (ρ i, x i, ρ (i + 1)) ∈ (A.union B).trans)
    (k : ℕ) (h0 : ρ 0 = Nat.pair k (Nat.unpair (ρ 0)).2) :
    ∀ i, ρ i = Nat.pair k (Nat.unpair (ρ i)).2 := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    obtain ⟨j, h1, h2⟩ := union_tag_step (hρ i)
    have : j = k := by
      have := h1.symm.trans ih
      exact (Nat.pair_eq_pair.1 this).1
    subst this; exact h2

theorem buchi_union (A B : Aut) (x : ℕ → ℕ) :
    (A.union B).BuchiAccepts x ↔ A.BuchiAccepts x ∨ B.BuchiAccepts x := by
  constructor
  · rintro ⟨ρ, h0, hρ, hf⟩
    have hdec : ∀ k, ρ 0 = Nat.pair k (Nat.unpair (ρ 0)).2 →
        ∀ i, ρ i = Nat.pair k (Nat.unpair (ρ i)).2 := union_run_tag hρ
    rcases List.mem_append.1 h0 with h0 | h0
    · obtain ⟨s, hs, hs'⟩ := List.mem_map.1 h0
      have ht := hdec 0 (by rw [← hs']; simp)
      left
      refine ⟨fun i => (Nat.unpair (ρ i)).2, by simpa [← hs'] using hs, fun i => ?_, fun N => ?_⟩
      · have := hρ i
        rw [ht i, ht (i + 1)] at this
        rcases List.mem_append.1 this with h | h
        · exact (mem_map_tagT_pair.1 h).2
        · exact absurd (mem_map_tagT_pair.1 h).1 (by norm_num)
      · obtain ⟨j, hj, hjf⟩ := hf N
        refine ⟨j, hj, ?_⟩
        rw [ht j] at hjf
        rcases List.mem_append.1 hjf with h | h
        · exact mem_map_pair.1 h
        · exact absurd (mem_map_pair'.1 h).1 (by norm_num)
    · obtain ⟨s, hs, hs'⟩ := List.mem_map.1 h0
      have ht := hdec 1 (by rw [← hs']; simp)
      right
      refine ⟨fun i => (Nat.unpair (ρ i)).2, by simpa [← hs'] using hs, fun i => ?_, fun N => ?_⟩
      · have := hρ i
        rw [ht i, ht (i + 1)] at this
        rcases List.mem_append.1 this with h | h
        · exact absurd (mem_map_tagT_pair.1 h).1 (by norm_num)
        · exact (mem_map_tagT_pair.1 h).2
      · obtain ⟨j, hj, hjf⟩ := hf N
        refine ⟨j, hj, ?_⟩
        rw [ht j] at hjf
        rcases List.mem_append.1 hjf with h | h
        · exact absurd (mem_map_pair'.1 h).1 (by norm_num)
        · exact mem_map_pair.1 h
  · rintro (⟨ρ, h0, hρ, hf⟩ | ⟨ρ, h0, hρ, hf⟩)
    · refine ⟨fun i => Nat.pair 0 (ρ i), List.mem_append_left _ (List.mem_map_of_mem h0),
        fun i => List.mem_append_left _ (tagT_mem (hρ i)), fun N => ?_⟩
      obtain ⟨j, hj, hjf⟩ := hf N
      exact ⟨j, hj, List.mem_append_left _ (List.mem_map_of_mem hjf)⟩
    · refine ⟨fun i => Nat.pair 1 (ρ i), List.mem_append_right _ (List.mem_map_of_mem h0),
        fun i => List.mem_append_right _ (tagT_mem (hρ i)), fun N => ?_⟩
      obtain ⟨j, hj, hjf⟩ := hf N
      exact ⟨j, hj, List.mem_append_right _ (List.mem_map_of_mem hjf)⟩

/-! ### Relabelling letters (partial: transitions with `g a = none` are discarded) -/

def relabelT (g : ℕ → Option ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (g t.2.1).elim (Nat.pair 1 0, 0, Nat.pair 1 0) fun b => (Nat.pair 0 t.1, b, Nat.pair 0 t.2.2)

def Aut.relabel (g : ℕ → Option ℕ) (A : Aut) : Aut :=
  ⟨A.trans.map (relabelT g), A.init.map (Nat.pair 0), A.final.map (Nat.pair 0)⟩

lemma mem_relabel {g : ℕ → Option ℕ} {A : Aut} {p b q' : ℕ} :
    (Nat.pair 0 p, b, q') ∈ (A.relabel g).trans ↔
      ∃ a q, (p, a, q) ∈ A.trans ∧ g a = some b ∧ q' = Nat.pair 0 q := by
  simp only [Aut.relabel, List.mem_map]
  constructor
  · rintro ⟨⟨p₀, a, q⟩, h, he⟩
    simp only [relabelT] at he
    cases hg : g a with
    | none =>
      rw [hg] at he
      simp only [Option.elim_none, Prod.mk.injEq, Nat.pair_eq_pair] at he
      omega
    | some b' =>
      rw [hg] at he
      simp only [Option.elim_some, Prod.mk.injEq, Nat.pair_eq_pair] at he
      obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := he
      exact ⟨a, q, h, hg, rfl⟩
  · rintro ⟨a, q, h, hg, rfl⟩
    exact ⟨⟨p, a, q⟩, h, by simp [relabelT, hg]⟩

lemma relabel_src_tag {g : ℕ → Option ℕ} {A : Aut} {p b q' : ℕ}
    (h : (Nat.pair 0 p, b, q') ∈ (A.relabel g).trans) : q' = Nat.pair 0 (Nat.unpair q').2 := by
  obtain ⟨a, q, -, -, rfl⟩ := mem_relabel.1 h
  simp

lemma relabel_run_tag {g : ℕ → Option ℕ} {A : Aut} {ρ : ℕ → ℕ} {x : ℕ → ℕ} {n : ℕ}
    (hρ : ∀ i, i < n → (ρ i, x i, ρ (i + 1)) ∈ (A.relabel g).trans)
    (h0 : ρ 0 = Nat.pair 0 (Nat.unpair (ρ 0)).2) :
    ∀ i, i ≤ n → ρ i = Nat.pair 0 (Nat.unpair (ρ i)).2 := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have h := hρ i (by omega)
    rw [ih (by omega)] at h
    exact relabel_src_tag h

theorem buchi_relabel (g : ℕ → Option ℕ) (A : Aut) (x : ℕ → ℕ) :
    (A.relabel g).BuchiAccepts x ↔ ∃ x', A.BuchiAccepts x' ∧ ∀ i, g (x' i) = some (x i) := by
  constructor
  · rintro ⟨ρ, h0, hρ, hf⟩
    obtain ⟨s, hs, hs'⟩ := List.mem_map.1 h0
    have ht : ∀ i, ρ i = Nat.pair 0 (Nat.unpair (ρ i)).2 := fun i =>
      relabel_run_tag (n := i) (fun j _ => hρ j) (by rw [← hs']; simp) i le_rfl
    have hstep : ∀ i, ∃ a, ((Nat.unpair (ρ i)).2, a, (Nat.unpair (ρ (i + 1))).2) ∈ A.trans ∧
        g a = some (x i) := by
      intro i
      have h := hρ i
      rw [ht i] at h
      obtain ⟨a, q, hq, hg, he⟩ := mem_relabel.1 h
      refine ⟨a, ?_, hg⟩
      rw [he]; simpa using hq
    choose x' hx' using hstep
    refine ⟨x', ⟨fun i => (Nat.unpair (ρ i)).2, by simpa [← hs'] using hs,
      fun i => (hx' i).1, fun N => ?_⟩, fun i => (hx' i).2⟩
    obtain ⟨j, hj, hjf⟩ := hf N
    refine ⟨j, hj, ?_⟩
    rw [ht j] at hjf
    exact mem_map_pair.1 hjf
  · rintro ⟨x', ⟨ρ, h0, hρ, hf⟩, hg⟩
    refine ⟨fun i => Nat.pair 0 (ρ i), List.mem_map_of_mem h0, fun i => ?_, fun N => ?_⟩
    · exact mem_relabel.2 ⟨x' i, ρ (i + 1), hρ i, hg i, rfl⟩
    · obtain ⟨j, hj, hjf⟩ := hf N
      exact ⟨j, hj, List.mem_map_of_mem hjf⟩

theorem accepts_relabel (g : ℕ → Option ℕ) (A : Aut) (u : List ℕ) :
    (A.relabel g).Accepts u ↔ ∃ w, A.Accepts w ∧ w.map g = u.map some := by
  constructor
  · rintro ⟨ρ, h0, hρ, hf⟩
    obtain ⟨s, hs, hs'⟩ := List.mem_map.1 h0
    have ht : ∀ i, i ≤ u.length → ρ i = Nat.pair 0 (Nat.unpair (ρ i)).2 :=
      relabel_run_tag (x := fun i => u.getD i 0) (fun j hj => by
        convert hρ j hj using 3; simp [hj]) (by rw [← hs']; simp)
    have hstep : ∀ i : Fin u.length, ∃ a,
        ((Nat.unpair (ρ i)).2, a, (Nat.unpair (ρ (i + 1))).2) ∈ A.trans ∧ g a = some u[i] := by
      intro i
      have h := hρ i i.2
      rw [ht i (by omega)] at h
      obtain ⟨a, q, hq, hg, he⟩ := mem_relabel.1 h
      refine ⟨a, ?_, hg⟩
      rw [he]; simpa using hq
    choose a ha using hstep
    refine ⟨List.ofFn a, ⟨fun i => (Nat.unpair (ρ i)).2, by simpa [← hs'] using hs,
      fun i hi => ?_, ?_⟩, ?_⟩
    · simp only [List.length_ofFn] at hi
      simpa using (ha ⟨i, hi⟩).1
    · simp only [List.length_ofFn]
      have := hf
      rw [ht u.length le_rfl] at this
      exact mem_map_pair.1 this
    · apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_ofFn]
      exact (ha ⟨i, by simpa using h2⟩).2
  · rintro ⟨w, ⟨ρ, h0, hρ, hf⟩, hw⟩
    have hlen : w.length = u.length := by
      simpa using congrArg List.length hw
    refine ⟨fun i => Nat.pair 0 (ρ i), List.mem_map_of_mem h0, fun i hi => ?_, ?_⟩
    · have hiw : i < w.length := by omega
      have hg : g w[i] = some u[i] := by
        have := congrArg (fun l => l[i]?) hw
        simpa [List.getElem?_map, hiw, hi] using this
      exact mem_relabel.2 ⟨w[i], ρ (i + 1), hρ i hiw, hg, rfl⟩
    · rw [← hlen]; exact List.mem_map_of_mem hf

/-! ### Prepending a finite word -/

def prepend (u : List ℕ) (x : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if h : i < u.length then u[i] else x (i - u.length)

lemma prepend_lt {u : List ℕ} {x : ℕ → ℕ} {i : ℕ} (h : i < u.length) : prepend u x i = u[i] := by
  simp [prepend, h]

lemma prepend_ge {u : List ℕ} {x : ℕ → ℕ} {i : ℕ} (h : u.length ≤ i) :
    prepend u x i = x (i - u.length) := by
  simp [prepend, Nat.not_lt.2 h]

lemma prepend_add {u : List ℕ} {x : ℕ → ℕ} (j : ℕ) : prepend u x (u.length + j) = x j := by
  rw [prepend_ge (by omega)]; congr 1; omega

/-! ### Concatenation `L(A) · c · L_ω(B)` -/

def Aut.concat (A : Aut) (c : ℕ) (B : Aut) : Aut :=
  ⟨A.trans.map (tagT 0) ++
      (A.final.flatMap fun f => B.init.map fun i => (Nat.pair 0 f, c, Nat.pair 1 i)) ++
      B.trans.map (tagT 1),
    A.init.map (Nat.pair 0), B.final.map (Nat.pair 1)⟩

lemma mem_bridge {A B : Aut} {c p a q : ℕ} :
    (p, a, q) ∈ (A.final.flatMap fun f => B.init.map fun i => (Nat.pair 0 f, c, Nat.pair 1 i)) ↔
      ∃ f i, f ∈ A.final ∧ i ∈ B.init ∧ p = Nat.pair 0 f ∧ a = c ∧ q = Nat.pair 1 i := by
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨f, hf, i, hi, rfl, rfl, rfl⟩; exact ⟨f, i, hf, hi, rfl, rfl, rfl⟩
  · rintro ⟨f, i, hf, hi, rfl, rfl, rfl⟩; exact ⟨f, hf, i, hi, rfl, rfl, rfl⟩

/-- Classification of transitions of a concatenation automaton. -/
lemma concat_trans_cases {A B : Aut} {c p a q : ℕ} (h : (p, a, q) ∈ (A.concat c B).trans) :
    (∃ p' q', p = Nat.pair 0 p' ∧ q = Nat.pair 0 q' ∧ (p', a, q') ∈ A.trans) ∨
    (∃ f i, f ∈ A.final ∧ i ∈ B.init ∧ p = Nat.pair 0 f ∧ a = c ∧ q = Nat.pair 1 i) ∨
    (∃ p' q', p = Nat.pair 1 p' ∧ q = Nat.pair 1 q' ∧ (p', a, q') ∈ B.trans) := by
  simp only [Aut.concat, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (mem_map_tagT.1 h)
  · exact Or.inr (Or.inl (mem_bridge.1 h))
  · exact Or.inr (Or.inr (mem_map_tagT.1 h))

lemma tag_pair (k s : ℕ) : (Nat.unpair (Nat.pair k s)).1 = k := by simp

theorem buchi_concat (A : Aut) (c : ℕ) (B : Aut) (x : ℕ → ℕ) :
    (A.concat c B).BuchiAccepts x ↔
      ∃ w x', A.Accepts w ∧ B.BuchiAccepts x' ∧ x = prepend (w ++ [c]) x' := by
  constructor
  · rintro ⟨ρ, h0, hρ, hf⟩
    -- tags
    let τ : ℕ → ℕ := fun i => (Nat.unpair (ρ i)).1
    let σ : ℕ → ℕ := fun i => (Nat.unpair (ρ i)).2
    have hρσ : ∀ i, ρ i = Nat.pair (τ i) (σ i) := fun i => (Nat.pair_unpair _).symm
    have hτ0 : τ 0 = 0 := by
      obtain ⟨s, -, hs⟩ := List.mem_map.1 h0
      simp [τ, ← hs]
    have hex : ∃ n, τ n = 1 := by
      obtain ⟨j, -, hj⟩ := hf 0
      obtain ⟨s, -, hs⟩ := List.mem_map.1 hj
      exact ⟨j, by simp [τ, ← hs]⟩
    classical
    let n := Nat.find hex
    have hn : τ n = 1 := Nat.find_spec hex
    have hlt : ∀ i < n, τ i ≠ 1 := fun i hi => Nat.find_min hex hi
    have hn0 : n ≠ 0 := by intro h; have := hn; rw [h, hτ0] at this; exact absurd this (by norm_num)
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn0
    -- before n: tag 0 and A-transitions
    have hA0 : ∀ i, i ≤ m → τ i = 0 := by
      intro i
      induction i with
      | zero => intro _; exact hτ0
      | succ i ih =>
        intro hi
        have hti := ih (by omega)
        have h := hρ i
        rw [hρσ i, hρσ (i + 1), hti] at h
        rcases concat_trans_cases h with ⟨p', q', h1, h2, -⟩ | ⟨f, j, -, -, -, -, h2⟩ |
            ⟨p', q', h1, -, -⟩
        · exact (Nat.pair_eq_pair.1 h2).1
        · have := (Nat.pair_eq_pair.1 h2).1
          exact absurd this (hlt (i + 1) (by omega))
        · exact absurd (Nat.pair_eq_pair.1 h1).1 (by norm_num)
    have hAstep : ∀ i, i < m → (σ i, x i, σ (i + 1)) ∈ A.trans := by
      intro i hi
      have h := hρ i
      rw [hρσ i, hρσ (i + 1), hA0 i (by omega), hA0 (i + 1) (by omega)] at h
      rcases concat_trans_cases h with ⟨p', q', h1, h2, h3⟩ | ⟨f, j, -, -, -, -, h2⟩ |
          ⟨p', q', h1, -, -⟩
      · rw [Nat.pair_eq_pair] at h1 h2
        rw [h1.2, h2.2]; exact h3
      · exact absurd (Nat.pair_eq_pair.1 h2).1 (by norm_num)
      · exact absurd (Nat.pair_eq_pair.1 h1).1 (by norm_num)
    have hbridge : σ m ∈ A.final ∧ x m = c ∧ σ (m + 1) ∈ B.init := by
      have h := hρ m
      rw [hρσ m, hρσ (m + 1), hA0 m le_rfl, ← hm, hn] at h
      rcases concat_trans_cases h with ⟨p', q', -, h2, -⟩ | ⟨f, j, hf', hj, h1, h2, h3⟩ |
          ⟨p', q', h1, -, -⟩
      · exact absurd (Nat.pair_eq_pair.1 h2).1 (by norm_num)
      · rw [Nat.pair_eq_pair] at h1 h3
        refine ⟨h1.2 ▸ hf', h2, ?_⟩
        rw [← hm, h3.2]; exact hj
      · exact absurd (Nat.pair_eq_pair.1 h1).1 (by norm_num)
    -- after n: tag 1 and B-transitions
    have hB1 : ∀ j, τ (n + j) = 1 := by
      intro j
      induction j with
      | zero => exact hn
      | succ j ih =>
        have h := hρ (n + j)
        rw [hρσ (n + j), hρσ (n + j + 1), ih] at h
        rcases concat_trans_cases h with ⟨p', q', h1, -, -⟩ | ⟨f, i, -, -, h1, -, -⟩ |
            ⟨p', q', -, h2, -⟩
        · exact absurd (Nat.pair_eq_pair.1 h1).1 (by norm_num)
        · exact absurd (Nat.pair_eq_pair.1 h1).1 (by norm_num)
        · exact (Nat.pair_eq_pair.1 h2).1
    have hBstep : ∀ j, (σ (n + j), x (n + j), σ (n + j + 1)) ∈ B.trans := by
      intro j
      have h := hρ (n + j)
      rw [hρσ (n + j), hρσ (n + j + 1), hB1 j, show n + j + 1 = n + (j + 1) by omega,
        hB1 (j + 1)] at h
      rcases concat_trans_cases h with ⟨p', q', h1, -, -⟩ | ⟨f, i, -, -, h1, -, -⟩ |
          ⟨p', q', h1, h2, h3⟩
      · exact absurd (Nat.pair_eq_pair.1 h1).1 (by norm_num)
      · exact absurd (Nat.pair_eq_pair.1 h1).1 (by norm_num)
      · rw [Nat.pair_eq_pair] at h1 h2
        rw [h1.2, show n + j + 1 = n + (j + 1) by omega, h2.2]; exact h3
    refine ⟨List.ofFn (fun i : Fin m => x i), fun j => x (n + j), ⟨σ, ?_, ?_, ?_⟩,
      ⟨fun j => σ (n + j), ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨s, hs, hs'⟩ := List.mem_map.1 h0
      simp only [σ, ← hs', Nat.unpair_pair]; exact hs
    · intro i hi
      simp only [List.length_ofFn] at hi
      simpa using hAstep i hi
    · simpa using hbridge.1
    · simpa [hm] using hbridge.2.2
    · intro j
      have := hBstep j
      simpa [Nat.add_assoc] using this
    · intro N
      obtain ⟨j, hj, hjf⟩ := hf (n + N)
      refine ⟨j - n, by omega, ?_⟩
      have hj' : n + (j - n) = j := by omega
      show σ (n + (j - n)) ∈ B.final
      rw [hj']
      rw [hρσ j] at hjf
      exact (mem_map_pair'.1 hjf).2
    · funext i
      rcases Nat.lt_or_ge i (m + 1) with hi | hi
      · rw [prepend_lt (by simpa using hi)]
        rcases Nat.lt_or_ge i m with hi' | hi'
        · rw [List.getElem_append_left (by simpa using hi')]
          simp
        · have : i = m := by omega
          subst this
          rw [List.getElem_append_right (by simp)]
          simp [hbridge.2.1]
      · rw [prepend_ge (by simpa using hi)]
        simp only [List.length_append, List.length_ofFn, List.length_singleton]
        congr 1; omega
  · rintro ⟨w, x', ⟨ρA, hA0, hAρ, hAf⟩, ⟨ρB, hB0, hBρ, hBf⟩, rfl⟩
    refine ⟨fun i => if i ≤ w.length then Nat.pair 0 (ρA i) else Nat.pair 1 (ρB (i - w.length - 1)),
      ?_, fun i => ?_, fun N => ?_⟩
    · show (if 0 ≤ w.length then _ else _) ∈ A.init.map (Nat.pair 0)
      rw [if_pos (Nat.zero_le _)]
      exact List.mem_map_of_mem hA0
    · simp only [Aut.concat, List.mem_append]
      rcases Nat.lt_trichotomy i w.length with hi | hi | hi
      · left; left
        rw [if_pos hi.le, if_pos (by omega)]
        rw [prepend_lt (by simp; omega), List.getElem_append_left hi]
        exact tagT_mem (hAρ i hi)
      · left; right
        subst hi
        rw [if_pos le_rfl, if_neg (by omega)]
        rw [prepend_lt (by simp)]
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton, show w.length + 1 - w.length - 1 = 0 by omega]
        exact mem_bridge.2 ⟨ρA w.length, ρB 0, hAf, hB0, rfl, by simp, rfl⟩
      · right
        rw [if_neg (by omega), if_neg (by omega)]
        rw [prepend_ge (by simp; omega)]
        simp only [List.length_append, List.length_singleton]
        have := tagT_mem (k := 1) (hBρ (i - w.length - 1))
        have e1 : i + 1 - w.length - 1 = i - w.length - 1 + 1 := by omega
        have e2 : i - (w.length + 1) = i - w.length - 1 := by omega
        rw [e1, e2]; exact this
    · obtain ⟨j, hj, hjf⟩ := hBf N
      refine ⟨j + w.length + 1, by omega, ?_⟩
      show (if j + w.length + 1 ≤ w.length then _ else _) ∈ B.final.map (Nat.pair 1)
      rw [if_neg (by omega), show j + w.length + 1 - w.length - 1 = j by omega]
      exact List.mem_map_of_mem hjf

/-! ### One-state loops: the full shift over a finite alphabet -/

def Aut.loops (L : List ℕ) : Aut := ⟨L.map fun a => (0, a, 0), [0], [0]⟩

theorem buchi_loops (L : List ℕ) (x : ℕ → ℕ) : (Aut.loops L).BuchiAccepts x ↔ ∀ i, x i ∈ L := by
  constructor
  · rintro ⟨ρ, -, hρ, -⟩ i
    obtain ⟨a, ha, he⟩ := List.mem_map.1 (hρ i)
    simp only [Prod.mk.injEq] at he
    rw [← he.2.1]; exact ha
  · intro h
    exact ⟨fun _ => 0, by simp [Aut.loops], fun i => List.mem_map.2 ⟨x i, h i, rfl⟩,
      fun N => ⟨N, le_rfl, by simp [Aut.loops]⟩⟩

end SoficSofic
