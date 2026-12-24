module

public import ThirteenOneBeatRouteSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology
open FiniteTopology.WeakTwoBlockDrop

def BeatChainToNoBeat : Nat → (P : Type) → [PartialOrder P] → Prop
  | 0, P, _ => NoBeat P
  | k + 1, P, _ => ∃ p : P, (UpBeat p ∨ DownBeat p) ∧
      BeatChainToNoBeat k {q : P // q ≠ p}

def complementOrderIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (p : P) : {q : P // q ≠ p} ≃o {v : Q // v ≠ e p} := by
  refine ⟨⟨fun x => ⟨e x,fun h => x.property (e.injective h)⟩,
      fun y => ⟨e.symm y, fun same => y.property ((e.apply_symm_apply y).symm.trans (congrArg e same))⟩,
      fun x => Subtype.ext (e.symm_apply_apply x),
      fun y => Subtype.ext (e.apply_symm_apply y)⟩, ?_⟩
  intro a b
  exact e.le_iff_le

theorem beatChain_orderIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {k : Nat} (e : P ≃o Q) (chain : BeatChainToNoBeat k P) : BeatChainToNoBeat k Q := by
  induction k generalizing P Q with
  | zero => exact (noBeat_orderIso_iff e).mp chain
  | succ k ih =>
      obtain ⟨point,beat,smaller⟩ := chain
      refine ⟨e point,?_,ih (complementOrderIso e point) smaller⟩
      rcases beat with ⟨a,lt,least⟩ | ⟨a,lt,greatest⟩
      · refine Or.inl ⟨e a,e.strictMono lt,fun y upper => ?_⟩
        have old : point < e.symm y := by simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono upper
        simpa only [OrderIso.apply_symm_apply] using e.monotone (least (e.symm y) old)
      · refine Or.inr ⟨e a,e.strictMono lt,fun y lower => ?_⟩
        have old : e.symm y < point := by simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono lower
        simpa only [OrderIso.apply_symm_apply] using e.monotone (greatest (e.symm y) old)

theorem append_beat_chain_certificate {n k : Nat} {r q : Rows}
    (ord : StrictOrder (n+1) r) (nextOrd : StrictOrder n q)
    (point : Fin (n+1)) (beat : beatWithin r (List.range (n+1)) point.val = true)
    (deletion : ∀ a b : Fin n, labelLE r (point.succAbove a) (point.succAbove b) ↔ labelLE q a b)
    (chain : BeatChainToNoBeat k (CategoryOrder nextOrd)) :
    BeatChainToNoBeat (k+1) (CategoryOrder ord) := by
  let p : CategoryOrder ord := point
  let iso : CategoryOrder nextOrd ≃o {q : CategoryOrder ord // q ≠ p} :=
    deleteMarkOrderIso ord nextOrd point deletion
  exact ⟨p,(beatWithin_full_iff ord p).mp beat,beatChain_orderIso iso chain⟩

#print axioms beatChain_orderIso
#print axioms append_beat_chain_certificate

end ThirteenNoBeatLayout.OneBeatCore