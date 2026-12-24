module

public import FiniteTopologyLSMarkedAtlasOneStep
public import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.MarkedOrder

universe u

/-- The marked label remains at the same index during reverse beat insertions. -/
def retainedLabel {base : Nat} (mark : Fin base) (extra : Nat) : Fin (base + extra) :=
  ⟨mark.val, mark.isLt.trans_le (Nat.le_add_right base extra)⟩

/-- Generate the literal extensions of a labelled marked core. Repeated
rows are removed after each step. -/
def markedPaddingRows {base : Nat} (seed : Rows) (mark : Fin base) : Nat → List Rows
  | 0 => [seed]
  | extra+1 =>
    let rows := (markedPaddingRows seed mark extra).flatMap fun old =>
      (markedBeatInsertionDescriptors old (retainedLabel mark extra)).map
        (appendDownUp (base+extra) old)
    (Std.HashSet.ofList rows).toList

theorem mem_markedPaddingRows_succ {base extra : Nat} {seed row : Rows} {mark : Fin base} :
    row ∈ markedPaddingRows seed mark (extra+1) ↔
      ∃ old ∈ markedPaddingRows seed mark extra,
        ∃ desc ∈ markedBeatInsertionDescriptors old (retainedLabel mark extra),
          appendDownUp (base+extra) old desc = row := by
  change row ∈ (Std.HashSet.ofList ((markedPaddingRows seed mark extra).flatMap fun old =>
    (markedBeatInsertionDescriptors old (retainedLabel mark extra)).map
      (appendDownUp (base+extra) old))).toList ↔ _
  rw [Std.HashSet.mem_toList]
  change (Std.HashSet.ofList _).contains row = true ↔ _
  rw [Std.HashSet.contains_ofList,List.contains_iff_mem]
  simp only [List.mem_flatMap,List.mem_map]

/-- Reverse reconstruction exhausts every actual marked order that reduces
to a given labelled core, with the actual marked label fixed by the isomorphism. -/
theorem markedPaddingRows_complete {M K : MarkedOrder.{u}} (path : Reduction M K)
    {base : Nat} {seed : Rows} (seedOrder : StrictOrder base seed)
    (mark : Fin base) (model : CategoryOrder seedOrder ≃o K.Point)
    (matched : model (show CategoryOrder seedOrder from mark) = K.mark) :
    ∃ extra, Nat.card M.Point = base + extra ∧
      ∃ row ∈ markedPaddingRows seed mark extra, ∃ order : StrictOrder (base+extra) row,
        ∃ label : CategoryOrder order ≃o M.Point,
          label (show CategoryOrder order from retainedLabel mark extra) = M.mark := by
  induction path with
  | done A =>
    have cardModel : Nat.card (CategoryOrder seedOrder) = base := by
      change Nat.card (Fin base) = base
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_fin _
    have size : Nat.card A.Point = base := (Nat.card_congr model.toEquiv).symm.trans cardModel
    exact ⟨0,by simpa using size,seed,by simp [markedPaddingRows],seedOrder,model,matched⟩
  | step A K removed dominator survives distinct beat tail ih =>
    obtain ⟨extra,oldSize,row,listed,order,label,onMark⟩ := ih model matched
    let oldLabel := retainedLabel mark extra
    let pin := encodePinnedDownUp order removed label
    have chosen : (label (show CategoryOrder order from oldLabel)).val = A.mark :=
      congrArg Subtype.val onMark
    have allowed : pin.descriptor ∈ markedBeatInsertionDescriptors row oldLabel :=
      (pin.mem_markedBeatInsertionDescriptors_iff oldLabel).mpr
        ⟨dominator, fun equal => distinct (equal.trans chosen),beat⟩
    have cardModel : Nat.card (CategoryOrder pin.order) = base+(extra+1) := by
      change Nat.card (Fin (base+extra+1)) = base+(extra+1)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_fin _
    have full : Nat.card A.Point = base+(extra+1) :=
      (Nat.card_congr pin.iso.toEquiv).symm.trans cardModel
    refine ⟨extra+1,full,_,mem_markedPaddingRows_succ.mpr ⟨row,listed,pin.descriptor,allowed,rfl⟩,
      pin.order,pin.iso,?_⟩
    exact (pin.old oldLabel).trans chosen

#print axioms markedPaddingRows_complete

end FiniteTopology.MarkedOrder
