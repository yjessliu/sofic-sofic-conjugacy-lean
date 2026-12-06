/- The star-space construction is primitive recursive (hence computable). -/
import SoficSofic.StarCons

namespace SoficSofic
namespace Star

open Primrec

variable {α : Type} [Primcodable α]

lemma pr_trans : Primrec Aut.trans :=
  (Primrec.fst.comp (Primrec.of_equiv (e := Aut.equivTuple))).of_eq fun _ => rfl
lemma pr_init : Primrec Aut.init :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := Aut.equivTuple)))).of_eq fun _ => rfl
lemma pr_final : Primrec Aut.final :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Aut.equivTuple)))).of_eq fun _ => rfl

lemma pr_mk {f : α → List (ℕ × ℕ × ℕ)} {g h : α → List ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => (⟨f a, g a, h a⟩ : Aut) :=
  ((Primrec.of_equiv_symm (e := Aut.equivTuple)).comp (hf.pair (hg.pair hh))).of_eq fun _ => rfl

lemma pr_dom : Primrec AESCode.dom :=
  (Primrec.fst.comp (Primrec.of_equiv (e := AESCode.equivPair))).of_eq fun _ => rfl
lemma pr_eqv : Primrec AESCode.eqv :=
  (Primrec.snd.comp (Primrec.of_equiv (e := AESCode.equivPair))).of_eq fun _ => rfl

lemma pr_map {β σ : Type} [Primcodable β] [Primcodable σ] {f : α → List β} (hf : Primrec f)
    {g : β → σ} (hg : Primrec g) : Primrec fun a => (f a).map g :=
  Primrec.list_map hf (hg.comp Primrec.snd).to₂

lemma pr_pairc (k : ℕ) : Primrec (Nat.pair k) := Primrec₂.natPair.comp (Primrec.const k) Primrec.id

lemma pr_tagT (k : ℕ) : Primrec (tagT k) :=
  ((pr_pairc k).comp Primrec.fst).pair
    ((Primrec.fst.comp Primrec.snd).pair ((pr_pairc k).comp (Primrec.snd.comp Primrec.snd)))

lemma pr_union {f g : α → Aut} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).union (g a) := by
  unfold Aut.union
  exact pr_mk
    (Primrec.list_append.comp (pr_map (pr_trans.comp hf) (pr_tagT 0))
      (pr_map (pr_trans.comp hg) (pr_tagT 1)))
    (Primrec.list_append.comp (pr_map (pr_init.comp hf) (pr_pairc 0))
      (pr_map (pr_init.comp hg) (pr_pairc 1)))
    (Primrec.list_append.comp (pr_map (pr_final.comp hf) (pr_pairc 0))
      (pr_map (pr_final.comp hg) (pr_pairc 1)))

lemma pr_relabelT {g : ℕ → Option ℕ} (hg : Primrec g) : Primrec (relabelT g) := by
  have := Primrec.option_casesOn (o := fun t : ℕ × ℕ × ℕ => g t.2.1)
    (f := fun _ => (Nat.pair 1 0, 0, Nat.pair 1 0))
    (g := fun t b => (Nat.pair 0 t.1, b, Nat.pair 0 t.2.2))
    (hg.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const _)
      (((pr_pairc 0).comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.pair ((pr_pairc 0).comp (Primrec.snd.comp (Primrec.snd.comp
          Primrec.fst))))).to₂
  exact this.of_eq fun t => by unfold relabelT; cases g t.2.1 <;> rfl

lemma pr_relabel {g : ℕ → Option ℕ} (hg : Primrec g) {f : α → Aut} (hf : Primrec f) :
    Primrec fun a => (f a).relabel g := by
  unfold Aut.relabel
  exact pr_mk (pr_map (pr_trans.comp hf) (pr_relabelT hg)) (pr_map (pr_init.comp hf) (pr_pairc 0))
    (pr_map (pr_final.comp hf) (pr_pairc 0))

lemma pr_concat (c : ℕ) {f g : α → Aut} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).concat c (g a) := by
  unfold Aut.concat
  have hbr : Primrec fun a => (f a).final.flatMap fun x => (g a).init.map fun i =>
      (Nat.pair 0 x, c, Nat.pair 1 i) :=
    Primrec.list_flatMap (pr_final.comp hf)
      (Primrec.list_map (pr_init.comp (hg.comp Primrec.fst))
        ((((pr_pairc 0).comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.const c).pair ((pr_pairc 1).comp Primrec.snd)))).to₂).to₂
  exact pr_mk
    (Primrec.list_append.comp (Primrec.list_append.comp (pr_map (pr_trans.comp hf) (pr_tagT 0)) hbr)
      (pr_map (pr_trans.comp hg) (pr_tagT 1)))
    (pr_map (pr_init.comp hf) (pr_pairc 0)) (pr_map (pr_final.comp hg) (pr_pairc 1))

lemma pr_loops {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => Aut.loops (f a) := by
  unfold Aut.loops
  exact pr_mk (pr_map hf ((Primrec.const 0).pair (Primrec.id.pair (Primrec.const 0))))
    (Primrec.const _) (Primrec.const _)

lemma pr_sig : Primrec sig := by
  unfold sig
  exact pr_map (pr_trans.comp pr_dom)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 4))

lemma pr_infL : Primrec infL := by
  unfold infL
  exact Primrec.list_cons.comp (Primrec.const 3) pr_sig

lemma pr_pairs {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => pairs (f a) := by
  unfold pairs
  exact Primrec.list_flatMap hf
    (Primrec.list_map (hf.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

lemma pr_gE : Primrec gE := by
  unfold gE
  have hc : PrimrecPred fun l : ℕ => (Nat.unpair l).1 = 0 ∨ (Nat.unpair l).2 = 0 :=
    PrimrecPred.or (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0))
  exact Primrec.ite hc (Primrec.const none)
    (Primrec.option_some.comp (Primrec₂.natPair.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 3))
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 3))))

lemma pr_Yaut : Primrec Yaut := by
  unfold Yaut binAut
  exact pr_union (pr_concat 2 (pr_relabel
      (Primrec.option_some.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 4))) pr_dom)
      (Primrec.const _))
    (pr_loops pr_infL)

lemma pr_Zaut : Primrec Zaut := by
  unfold Zaut
  refine pr_union (pr_relabel (Primrec.option_some.comp
    (Primrec₂.natPair.comp Primrec.id Primrec.id)) pr_Yaut) ?_
  refine pr_union (pr_concat _ (pr_relabel (Primrec.option_some.comp (Primrec₂.natPair.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 4))
    (Primrec.nat_add.comp Primrec.id (Primrec.const 4)))) pr_dom) (Primrec.const _)) ?_
  exact pr_union (pr_concat _ (pr_relabel pr_gE pr_eqv) (Primrec.const _))
    (pr_loops (pr_pairs pr_infL))

theorem primrec_star : Primrec star := by
  have : Primrec fun e : AESCode => CASCode.equivPair.symm (Yaut e, Zaut e) :=
    (Primrec.of_equiv_symm (e := CASCode.equivPair)).comp (pr_Yaut.pair pr_Zaut)
  exact this.of_eq fun _ => rfl

theorem computable_star : Computable star := primrec_star.to_comp

end Star
end SoficSofic
