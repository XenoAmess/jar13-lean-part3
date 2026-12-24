module

public import FiniteTopologyR865OrdinaryFourElevenBankOrder
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoDisconnectedRetract
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour444

open Topology SortedLayerCatalogue

universe u v

/-- The exact variants of a fixed 444 row in the original ordinary-four archive. -/
inductive Evidence where
  | direct
  | disconnected (cut : Nat)
  | archived (labels : List Nat) (witness : GapTwoPilotRow)

structure RowRecord where
  rows : Rows
  evidence : Evidence

def RowRecord.check (record : RowRecord) : Bool :=
  match record.evidence with
  | .direct => lowDimensionalPairPartitionCheck 2 12 record.rows
  | .disconnected cut => disconnectionCheck 12 record.rows cut
  | .archived labels witness =>
      (witness.rows.length == 12) &&
        (rowRelabelingCheckFast 12 record.rows witness.rows labels.toArray && witness.check 4)

/-- Verify the lower bound without reconstructing the legacy string or hash map. -/
theorem source_ge_three_of_checked_record {record : RowRecord}
    (checked : record.check = true) (order : StrictOrder 12 record.rows)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {Q : Type v} [PartialOrder Q] (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) (diagram : WeakDeletionOrderRetract x Q)
    (iso : CategoryOrder order ≃o Q) {a : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  rcases record with ⟨rows, evidence⟩
  cases evidence with
  | direct =>
      let incl : CategoryOrder order →o Q := ⟨iso, iso.monotone⟩
      let proj : Q →o CategoryOrder order := ⟨iso.symm, iso.symm.monotone⟩
      let labelled := diagram.comp incl proj (fun q => iso.symm_apply_apply q)
      exact source_gt_of_lowDimensionalPairPartitionCheck checked order labelled weak before
  | disconnected cut =>
      exact (not_retract_of_checked_disconnection weak connected diagram order iso.symm checked).elim
  | archived labels witness =>
      have fields := checked
      simp only [RowRecord.check, Bool.and_eq_true] at fields
      obtain ⟨length, compared, chart⟩ := fields
      have width : witness.rows.length = 12 := beq_iff_eq.mp length
      have legal : orderCheck 12 witness.rows = true := by
        simpa only [width] using GapTwoPilotRow.orderCheck_of_check chart
      let targetOrder : StrictOrder 12 witness.rows := orderCheck_sound legal
      rw [rowRelabelingCheckFast_eq] at compared
      obtain ⟨same⟩ := (isomorphic_iff_orderIso order targetOrder).mp (rowRelabelingCheck_sound compared)
      let naturalOrder : StrictOrder witness.rows.length witness.rows := width.symm ▸ targetOrder
      let adjust : @OrderIso (CategoryOrder naturalOrder) (CategoryOrder targetOrder)
          naturalOrder.toPartialOrder.toLE targetOrder.toPartialOrder.toLE :=
        rowOrderSizeIso width naturalOrder
      let toSource := @OrderIso.symm (CategoryOrder order) (CategoryOrder targetOrder)
        order.toPartialOrder.toLE targetOrder.toPartialOrder.toLE same
      let transferred := @OrderIso.trans (CategoryOrder targetOrder) (CategoryOrder order) Q
        targetOrder.toPartialOrder.toLE order.toPartialOrder.toLE inferInstance toSource iso
      let combined := @OrderIso.trans (CategoryOrder naturalOrder) (CategoryOrder targetOrder) Q
        naturalOrder.toPartialOrder.toLE targetOrder.toPartialOrder.toLE inferInstance adjust transferred
      exact witness.source_ge_target_sub_one chart naturalOrder weak diagram combined before after

#print axioms source_ge_three_of_checked_record

end FiniteTopology.HighTarget.R865OrdinaryFour444
