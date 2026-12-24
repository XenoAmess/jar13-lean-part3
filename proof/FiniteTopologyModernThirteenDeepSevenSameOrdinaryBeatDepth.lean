module

public import FiniteTopologyModernThirteenDeepSevenSameOrdinaryIntermediateTransport
import all FiniteTopologyDeepEightRelabelIntermediate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open DeepEightCatalogue
open private addedVertexComplement from FiniteTopologyDeepEightRelabelIntermediate

/-- Existence of a specified number of successive ordinary beat deletions. -/
def OrdinaryBeatDepth (depth : Nat) (P : Type*) [PartialOrder P] : Prop :=
  match depth with
  | 0 => True
  | next + 1 => ∃ x : P, (UpBeat x ∨ DownBeat x) ∧
      OrdinaryBeatDepth next {y : P // y ≠ x}

def complementOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (x : P) :
    {y : P // y ≠ x} ≃o {z : Q // z ≠ e x} :=
  ⟨⟨fun y => ⟨e y, fun atPin => y.property (e.injective atPin)⟩,
    fun z => ⟨e.symm z, fun atPin => z.property
      ((e.apply_symm_apply z).symm.trans (congrArg e atPin))⟩,
    fun _ => Subtype.ext (e.symm_apply_apply _),
    fun _ => Subtype.ext (e.apply_symm_apply _)⟩,
    fun {a b} => e.le_iff_le⟩

theorem OrdinaryBeatDepth.of_orderIso {depth : Nat} {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (present : OrdinaryBeatDepth depth P) (e : P ≃o Q) : OrdinaryBeatDepth depth Q := by
  induction depth generalizing P Q with
  | zero => trivial
  | succ depth ih =>
    obtain ⟨x,beat,later⟩ := present
    have found : ∃ y, BeatDominatedBy x y := by
      rcases beat with ⟨y,related,least⟩ | ⟨y,related,greatest⟩
      · exact ⟨y,Or.inl ⟨related,least⟩⟩
      · exact ⟨y,Or.inr ⟨related,greatest⟩⟩
    obtain ⟨y,dominator⟩ := found
    exact ⟨e x,(dominator.of_orderIso e).isBeat,ih later (complementOrderIso e x)⟩

theorem OrdinaryBeatDepth.of_extension {depth n : Nat} {r : Rows} {d : DownUpDescriptor}
    (order : StrictOrder (n+1) (appendDownUp n r d))
    (admitted : d ∈ beatInsertionDescriptors n r)
    (prior : OrdinaryBeatDepth depth (CategoryOrder (preInsertionOrder order))) :
    OrdinaryBeatDepth (depth+1) (CategoryOrder order) := by
  obtain ⟨anchor,atAnchor⟩ := mem_beatInsertionDescriptors_iff_exists_at.mp admitted
  exact ⟨Fin.last n,(beatInsertionDescriptorsAt_dominated order atAnchor).isBeat,
    prior.of_orderIso (addedVertexComplement order)⟩

theorem OrdinaryBeatDepth.has_three {P : Type*} [PartialOrder P] (depth : OrdinaryBeatDepth 3 P) :
    ∃ (x : P), (UpBeat x ∨ DownBeat x) ∧ ∃ (y : {p : P // p ≠ x}), (UpBeat y ∨ DownBeat y) ∧
      ∃ z : {p : {q : P // q ≠ x} // p ≠ y}, (UpBeat z ∨ DownBeat z) := by
  obtain ⟨x,first,y,second,z,third,_⟩ := depth
  exact ⟨x,first,y,second,z,third⟩

#print axioms OrdinaryBeatDepth.of_orderIso
#print axioms OrdinaryBeatDepth.of_extension
#print axioms OrdinaryBeatDepth.has_three

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
