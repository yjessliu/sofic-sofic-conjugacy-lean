/- The star-space construction `E ↦ A_E` (as two Büchi automata) and the languages they accept. -/
import SoficSofic.Automata

namespace SoficSofic
namespace Star

/-! Letters of `Y`: `0, 1` binary digits, `2` the separator `#`, `3` the filler `⋆`,
`a + 4` the letter `a` of the domain alphabet `Σ`. -/

/-- encoded letters occurring in the domain automaton -/
def sig (e : AESCode) : List ℕ := e.dom.trans.map fun t => t.2.1 + 4

/-- alphabet of the part `Y_∞ = (Σ ∪ {⋆})^ℕ` -/
def infL (e : AESCode) : List ℕ := 3 :: sig e

def pairs (L : List ℕ) : List ℕ := L.flatMap fun a => L.map fun b => Nat.pair a b

def binAut : Aut := Aut.loops [0, 1]

def Yaut (e : AESCode) : Aut :=
  ((e.dom.relabel fun a => some (a + 4)).concat 2 binAut).union (Aut.loops (infL e))

/-- `r(x) = r(x')`: equal, or `u01^ω` vs `u10^ω` (either order). States: 0 = equal so far,
1 = seen (0,1), 2 = seen (1,0). -/
def ReqAut : Aut :=
  ⟨[(0, Nat.pair 0 0, 0), (0, Nat.pair 1 1, 0), (0, Nat.pair 0 1, 1), (0, Nat.pair 1 0, 2),
    (1, Nat.pair 1 0, 1), (2, Nat.pair 0 1, 2)], [0], [0, 1, 2]⟩

/-- both tails are `10^ω` or `01^ω` (the binary expansions of 1/2). -/
def HalfAut : Aut :=
  ⟨[(0, Nat.pair 0 0, 1), (0, Nat.pair 0 1, 2), (0, Nat.pair 1 0, 3), (0, Nat.pair 1 1, 4),
    (1, Nat.pair 1 1, 1), (2, Nat.pair 1 0, 2), (3, Nat.pair 0 1, 3), (4, Nat.pair 0 0, 4)],
    [0], [1, 2, 3, 4]⟩

/-- translate an unpadded letter `(a+1, b+1)` of the `E`-automaton to the letter `(a+4, b+4)`;
padded letters are dropped. -/
def gE (l : ℕ) : Option ℕ :=
  if (Nat.unpair l).1 = 0 ∨ (Nat.unpair l).2 = 0 then none
  else some (Nat.pair ((Nat.unpair l).1 + 3) ((Nat.unpair l).2 + 3))

def Zaut (e : AESCode) : Aut :=
  ((Yaut e).relabel fun l => some (Nat.pair l l)).union
    (((e.dom.relabel fun a => some (Nat.pair (a + 4) (a + 4))).concat (Nat.pair 2 2) ReqAut).union
      (((e.eqv.relabel gE).concat (Nat.pair 2 2) HalfAut).union (Aut.loops (pairs (infL e)))))

/-- The star space `A_E`. -/
def star (e : AESCode) : CASCode := ⟨Yaut e, Zaut e⟩

/-! ### Semantics -/

def glue (w : List ℕ) (x : ℕ → ℕ) : ℕ → ℕ := prepend (w.map (· + 4) ++ [2]) x

def Bin (x : ℕ → ℕ) : Prop := ∀ i, x i ∈ [0, 1]

def InfS (e : AESCode) (y : ℕ → ℕ) : Prop := ∀ i, y i ∈ infL e

def ReqRel (x x' : ℕ → ℕ) : Prop := ReqAut.BuchiAccepts (pairSeq x x')
def HalfRel (x x' : ℕ → ℕ) : Prop := HalfAut.BuchiAccepts (pairSeq x x')

lemma map_some_inj {u v : List ℕ} (h : u.map some = v.map some) : u = v :=
  (List.map_injective_iff.2 (Option.some_injective ℕ)) h

theorem mem_carrier (e : AESCode) (y : ℕ → ℕ) :
    y ∈ (star e).carrier ↔ (∃ w ∈ e.D, ∃ x, Bin x ∧ y = glue w x) ∨ InfS e y := by
  simp only [CASCode.carrier, star, Set.mem_ofPred_eq, Yaut, buchi_union, buchi_concat,
    accepts_relabel, binAut, buchi_loops, InfS]
  constructor
  · rintro (⟨u, x, ⟨w, hw, hwu⟩, hx, rfl⟩ | h)
    · left
      refine ⟨w, hw, x, hx, ?_⟩
      have : u = w.map (· + 4) := map_some_inj (by rw [← hwu]; simp)
      subst this; rfl
    · exact Or.inr h
  · rintro (⟨w, hw, x, hx, rfl⟩ | h)
    · left
      exact ⟨w.map (· + 4), x, ⟨w, hw, by simp⟩, hx, rfl⟩
    · exact Or.inr h

/-- Splitting a paired sequence that starts with a known finite word. -/
lemma pairSeq_eq_prepend {y y' : ℕ → ℕ} {v : List ℕ} {z : ℕ → ℕ} :
    pairSeq y y' = prepend v z ↔
      y = prepend (v.map fun l => (Nat.unpair l).1) (fun i => (Nat.unpair (z i)).1) ∧
      y' = prepend (v.map fun l => (Nat.unpair l).2) (fun i => (Nat.unpair (z i)).2) := by
  constructor
  · intro h
    constructor <;> funext i <;> have := congrFun h i <;> simp only [pairSeq] at this
    · rcases Nat.lt_or_ge i v.length with hi | hi
      · rw [prepend_lt (by simpa using hi)]; rw [prepend_lt hi] at this; simp [← this]
      · rw [prepend_ge (by simpa using hi)]; rw [prepend_ge hi] at this; simp [← this]
    · rcases Nat.lt_or_ge i v.length with hi | hi
      · rw [prepend_lt (by simpa using hi)]; rw [prepend_lt hi] at this; simp [← this]
      · rw [prepend_ge (by simpa using hi)]; rw [prepend_ge hi] at this; simp [← this]
  · rintro ⟨rfl, rfl⟩
    funext i
    simp only [pairSeq]
    rcases Nat.lt_or_ge i v.length with hi | hi
    · rw [prepend_lt (by simpa using hi), prepend_lt (by simpa using hi), prepend_lt hi]
      simp
    · rw [prepend_ge (by simpa using hi), prepend_ge (by simpa using hi), prepend_ge hi]
      simp

lemma pairSeq_glue (w w' : List ℕ) (h : w.length = w'.length) (x x' : ℕ → ℕ) :
    pairSeq (glue w x) (glue w' x') =
      prepend ((List.zipWith (fun a b => Nat.pair (a + 4) (b + 4)) w w') ++ [Nat.pair 2 2])
        (pairSeq x x') := by
  rw [pairSeq_eq_prepend]
  have e1 : (List.zipWith (fun a b => Nat.pair (a + 4) (b + 4)) w w').map
      (fun l => (Nat.unpair l).1) = w.map (· + 4) := by
    apply List.ext_getElem (by simp [h])
    intro i h1 h2; simp
  have e2 : (List.zipWith (fun a b => Nat.pair (a + 4) (b + 4)) w w').map
      (fun l => (Nat.unpair l).2) = w'.map (· + 4) := by
    apply List.ext_getElem (by simp [h])
    intro i h1 h2; simp
  simp only [List.map_append, e1, e2, List.map_cons, List.map_nil, Nat.unpair_pair]
  exact ⟨by simp [glue, pairSeq], by simp [glue, pairSeq]⟩

lemma pairSeq_glue_same (w : List ℕ) (x x' : ℕ → ℕ) :
    pairSeq (glue w x) (glue w x') =
      prepend ((w.map fun a => Nat.pair (a + 4) (a + 4)) ++ [Nat.pair 2 2]) (pairSeq x x') := by
  rw [pairSeq_glue w w rfl]
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp

lemma mem_pairs {L : List ℕ} {a b : ℕ} : Nat.pair a b ∈ pairs L ↔ a ∈ L ∧ b ∈ L := by
  simp only [pairs, List.mem_flatMap, List.mem_map, Nat.pair_eq_pair]
  constructor
  · rintro ⟨a', ha, b', hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

/-- The four parts of `Z`: diagonal, arcs, midpoint gluing, and `Y_∞²`. -/
theorem rel_iff (e : AESCode) (y y' : ℕ → ℕ) :
    (star e).rel y y' ↔
      (y = y' ∧ y ∈ (star e).carrier) ∨
      (∃ w ∈ e.D, ∃ x x', ReqRel x x' ∧ y = glue w x ∧ y' = glue w x') ∨
      (∃ w w', w.length = w'.length ∧ e.E w w' ∧
        ∃ x x', HalfRel x x' ∧ y = glue w x ∧ y' = glue w' x') ∨
      (InfS e y ∧ InfS e y') := by
  simp only [CASCode.rel, star, Zaut, buchi_union]
  apply or_congr
  · -- diagonal
    rw [buchi_relabel]
    constructor
    · rintro ⟨y'', hy'', hg⟩
      have h1 : ∀ i, y'' i = y i ∧ y'' i = y' i := fun i => by
        have := hg i
        simp only [Option.some.injEq, pairSeq, Nat.pair_eq_pair] at this
        exact this
      have e1 : y'' = y := funext fun i => (h1 i).1
      have e2 : y'' = y' := funext fun i => (h1 i).2
      subst e1; subst e2
      exact ⟨rfl, hy''⟩
    · rintro ⟨rfl, hy⟩
      exact ⟨y, hy, fun i => rfl⟩
  apply or_congr
  · -- arcs
    rw [buchi_concat]
    constructor
    · rintro ⟨u, z, hu, hz, hpz⟩
      obtain ⟨w, hw, hwu⟩ := (accepts_relabel _ _ _).1 hu
      have hu' : u = w.map fun a => Nat.pair (a + 4) (a + 4) := map_some_inj (by rw [← hwu]; simp)
      subst hu'
      obtain ⟨rfl, rfl⟩ := pairSeq_eq_prepend.1 hpz
      refine ⟨w, hw, fun i => (Nat.unpair (z i)).1, fun i => (Nat.unpair (z i)).2, ?_, ?_, ?_⟩
      · unfold ReqRel pairSeq; simpa using hz
      · simp [glue, Function.comp_def]
      · simp [glue, Function.comp_def]
    · rintro ⟨w, hw, x, x', hxx, rfl, rfl⟩
      refine ⟨w.map fun a => Nat.pair (a + 4) (a + 4), pairSeq x x',
        (accepts_relabel _ _ _).2 ⟨w, hw, by simp⟩, hxx, pairSeq_glue_same w x x'⟩
  apply or_congr
  · -- midpoints
    rw [buchi_concat]
    constructor
    · rintro ⟨u, z, hu, hz, hpz⟩
      obtain ⟨v, hv, hvu⟩ := (accepts_relabel _ _ _).1 hu
      have hlen : v.length = u.length := by simpa using congrArg List.length hvu
      have hgi : ∀ i (h : i < v.length), gE v[i] = some (u[i]'(hlen ▸ h)) := by
        intro i h
        have := congrArg (fun l => l[i]?) hvu
        simpa [h, hlen ▸ h] using this
      -- decode
      have hdec : ∀ i (h : i < v.length), 1 ≤ (Nat.unpair v[i]).1 ∧ 1 ≤ (Nat.unpair v[i]).2 ∧
          u[i]'(hlen ▸ h) = Nat.pair ((Nat.unpair v[i]).1 + 3) ((Nat.unpair v[i]).2 + 3) := by
        intro i h
        have := hgi i h
        unfold gE at this
        split_ifs at this with hc
        simp only [Option.some.injEq] at this
        refine ⟨by omega, by omega, this.symm⟩
      let w := v.map fun l => (Nat.unpair l).1 - 1
      let w' := v.map fun l => (Nat.unpair l).2 - 1
      have hv' : conv w w' = v := by
        apply List.ext_getElem (by simp [conv, w, w'])
        intro i h1 h2
        have h3 := hdec i h2
        simp only [conv, List.getElem_map, List.getElem_range, padAt, w, w',
          List.length_map, h2, dite_true]
        rw [show (Nat.unpair v[i]).1 - 1 + 1 = (Nat.unpair v[i]).1 by omega,
          show (Nat.unpair v[i]).2 - 1 + 1 = (Nat.unpair v[i]).2 by omega, Nat.pair_unpair]
      have hu : u = List.zipWith (fun a b => Nat.pair (a + 4) (b + 4)) w w' := by
        apply List.ext_getElem (by simp [w, w', hlen])
        intro i h1 h2
        have h3 := hdec i (by omega)
        simp only [List.getElem_zipWith, List.getElem_map, w, w']
        rw [h3.2.2]
        congr 1 <;> omega
      refine ⟨w, w', by simp [w, w'], by unfold AESCode.E; rw [hv']; exact hv,
        fun i => (Nat.unpair (z i)).1, fun i => (Nat.unpair (z i)).2, ?_, ?_⟩
      · unfold HalfRel pairSeq; simpa using hz
      · obtain ⟨h1, h2⟩ := pairSeq_eq_prepend.1 hpz
        have hu1 : (u ++ [Nat.pair 2 2]).map (fun l => (Nat.unpair l).1) =
            w.map (· + 4) ++ [2] := by
          rw [hu]; simp only [List.map_append, List.map_cons, List.map_nil, Nat.unpair_pair]
          congr 1
          apply List.ext_getElem (by simp [w, w']); intro i _ _; simp
        have hu2 : (u ++ [Nat.pair 2 2]).map (fun l => (Nat.unpair l).2) =
            w'.map (· + 4) ++ [2] := by
          rw [hu]; simp only [List.map_append, List.map_cons, List.map_nil, Nat.unpair_pair]
          congr 1
          apply List.ext_getElem (by simp [w, w']); intro i _ _; simp
        rw [hu1] at h1; rw [hu2] at h2
        exact ⟨h1, h2⟩
    · rintro ⟨w, w', hl, hE, x, x', hxx, rfl, rfl⟩
      refine ⟨List.zipWith (fun a b => Nat.pair (a + 4) (b + 4)) w w', pairSeq x x',
        (accepts_relabel _ _ _).2 ⟨conv w w', hE, ?_⟩, hxx, pairSeq_glue w w' hl x x'⟩
      apply List.ext_getElem (by simp [conv, hl])
      intro i h1 h2
      have hi : i < w.length := by simpa [conv, hl] using h1
      have hi' : i < w'.length := hl ▸ hi
      simp [conv, padAt, hi, hi', gE]
  · -- infinity
    rw [buchi_loops]
    simp only [InfS, pairSeq, mem_pairs]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

end Star
end SoficSofic
