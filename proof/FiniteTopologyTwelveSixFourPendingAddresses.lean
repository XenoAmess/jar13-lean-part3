module

public import FiniteTopologyTwelveSixFourNoBeatArchiveGate

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open WeakDeletionMaskedBeat

/-- A present index must name the exact greedy contraction of the marked deletion.
An absent index requires a proof that the mark is ineligible. -/
def pendingCheckAt (targets : Array Rows) (row : Rows) (indices : Array (Option Nat)) : Bool :=
  let up := upperMasks 12 row
  let down := lowerMasks 12 row
  (List.finRange 12).all fun mark =>
    match (indices[mark.val]?).join with
    | none => !maskedWeak up down mark
    | some position => targets[position]? == some (Floor.survivor row mark)

theorem pendingCheck_of_addresses {targets : List Rows} {row : Rows} {indices : Array (Option Nat)}
    (checked : pendingCheckAt targets.toArray row indices = true) :
    pendingCheck targets row = true := by
  apply List.all_eq_true.mpr
  intro mark listed
  have accepted := List.all_eq_true.mp checked mark listed
  change (match (indices[mark.val]?).join with
    | none => !(maskedWeak (upperMasks 12 row) (lowerMasks 12 row) mark)
    | some position => targets.toArray[position]? == some (Floor.survivor row mark)) = true at accepted
  apply Bool.or_eq_true_iff.mpr
  cases key : (indices[mark.val]?).join with
  | none =>
    exact Or.inl (by simpa only [key] using accepted)
  | some address =>
    have hit : targets[address]? = some (Floor.survivor row mark) := by
      have selected : (targets.toArray[address]? == some (Floor.survivor row mark)) = true :=
        by simpa only [key] using accepted
      simpa only [List.getElem?_toArray] using beq_iff_eq.mp selected
    exact Or.inr (List.contains_iff_mem.mpr (List.mem_of_getElem? hit))

theorem pendingChecks_of_addresses {targets : List Rows} {plans : List (Rows × Array (Option Nat))}
    (checked : plans.all (fun item => pendingCheckAt targets.toArray item.1 item.2) = true) :
    (plans.map Prod.fst).all (pendingCheck targets) = true := by
  apply List.all_eq_true.mpr
  intro row listed
  obtain ⟨⟨raw, marks⟩, archived, rfl⟩ := List.mem_map.mp listed
  exact pendingCheck_of_addresses (List.all_eq_true.mp checked (raw, marks) archived)

#print axioms pendingCheck_of_addresses
#print axioms pendingChecks_of_addresses

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
