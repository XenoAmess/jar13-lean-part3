module

public import FiniteTopologyR865OrdinaryFour245Encoding
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel
public import FiniteTopologyLSWeakDeletionHighTargetRowOrderSizeIso
public import FiniteTopologyR865OrdinaryFour245FloorBank00
public import FiniteTopologyR865OrdinaryFour245FloorBank01
public import FiniteTopologyR865OrdinaryFour245FloorBank02
public import FiniteTopologyR865OrdinaryFour245FloorBank03
public import FiniteTopologyR865OrdinaryFour245FloorBank04
public import FiniteTopologyR865OrdinaryFour245FloorBank05
public import FiniteTopologyR865OrdinaryFour245FloorBank06
public import FiniteTopologyR865OrdinaryFour245FloorBank07
public import FiniteTopologyR865OrdinaryFour245FloorBank08
public import FiniteTopologyR865OrdinaryFour245FloorBank09
public import FiniteTopologyR865OrdinaryFour245FloorBank10
public import FiniteTopologyR865OrdinaryFour245FloorBank11
public import FiniteTopologyR865OrdinaryFour245FloorBank12
public import FiniteTopologyR865OrdinaryFour245FloorBank13
public import FiniteTopologyR865OrdinaryFour245FloorBank14

@[expose] public section

namespace FiniteTopology.HighTarget

open Topology SortedLayerCatalogue R865OrdinaryFour245

universe u v

def pilotFloorParts : Array (List GapTwoPilotRow) :=
  #[Bank00.rows, Bank01.rows, Bank02.rows, Bank03.rows, Bank04.rows,
    Bank05.rows, Bank06.rows, Bank07.rows, Bank08.rows, Bank09.rows,
    Bank10.rows, Bank11.rows, Bank12.rows, Bank13.rows, Bank14.rows]

def pilotFloorRows : List GapTwoPilotRow := pilotFloorParts.toList.flatten

theorem pilotFloorRows_checked : pilotFloorRows.all (GapTwoPilotRow.check 4) = true := by
  simp [pilotFloorRows, pilotFloorParts, Bank00.rows_checked, Bank01.rows_checked,
    Bank02.rows_checked, Bank03.rows_checked, Bank04.rows_checked,
    Bank05.rows_checked, Bank06.rows_checked, Bank07.rows_checked,
    Bank08.rows_checked, Bank09.rows_checked, Bank10.rows_checked,
    Bank11.rows_checked, Bank12.rows_checked, Bank13.rows_checked, Bank14.rows_checked]

def pilotFloorRow? (index : Nat) : Option GapTwoPilotRow :=
  match pilotFloorParts[index / 16]? with
  | none => none
  | some block => block[index % 16]?

private theorem pilotFloorRow_mem {index : Nat} {row : GapTwoPilotRow}
    (seen : pilotFloorRow? index = some row) : row ∈ pilotFloorRows := by
  unfold pilotFloorRow? at seen
  cases block : pilotFloorParts[index / 16]? with
  | none => simp [block] at seen
  | some current =>
    have whereBlock : current ∈ pilotFloorParts :=
      Array.mem_iff_getElem?.mpr ⟨index / 16, block⟩
    have whereRow : row ∈ current :=
      List.mem_iff_getElem?.mpr ⟨index % 16, by simpa only [block] using seen⟩
    exact List.mem_flatten.mpr ⟨current, Array.mem_toList_iff.mpr whereBlock, whereRow⟩

def pilotPackedKey (pattern : Fin 3) (caps : List Nat) : Nat :=
  caps.foldl (fun acc bitset => acc * 64 + bitset) pattern.val

/-- Confirm an explicit permutation into an already checked row. -/
def pilotRelabelMatches (hints : PackedRelabelIndex) (pattern : Fin 3) (caps : List Nat) : Bool :=
  let current := pilotRows pattern caps
  !pilotRosterEligible current ||
    match hints.find? (pilotPackedKey pattern caps) with
    | none => false
    | some hint =>
      match pilotFloorRow? hint.representative with
      | none => false
      | some record =>
        (record.rows.length == 11) && (orderCheck 11 record.rows &&
          rowRelabelingCheckFast 11 current record.rows hint.permutation)

/-- A checked geometric match provides the stated floor on every source
which retracts onto the order encoded by the current row. -/
theorem source_ge_three_of_pilot_relabeling
    {hints : PackedRelabelIndex} {pattern : Fin 3} {caps : List Nat}
    (matched : pilotRelabelMatches hints pattern caps = true)
    (eligible : pilotRosterEligible (pilotRows pattern caps) = true)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {Q : Type v} [PartialOrder Q] (weak : IsWeakPoint x) (diagram : WeakDeletionOrderRetract x Q)
    (actual : ∀ order : StrictOrder 11 (pilotRows pattern caps), Nonempty (CategoryOrder order ≃o Q))
    {a : Nat} (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  simp only [pilotRelabelMatches, eligible, Bool.not_true, Bool.false_or] at matched
  cases hint : hints.find? (pilotPackedKey pattern caps) with
  | none => simp [hint] at matched
  | some proposal =>
    cases chosen : pilotFloorRow? proposal.representative with
    | none => simp [hint, chosen] at matched
    | some record =>
      simp only [hint, chosen, Bool.and_eq_true] at matched
      obtain ⟨width, legal, compared⟩ := matched
      have widthEq : record.rows.length = 11 := beq_iff_eq.mp width
      have inputLegal := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp eligible).1).1
      let sourceOrder : StrictOrder 11 (pilotRows pattern caps) := orderCheck_sound inputLegal
      let targetOrder : StrictOrder 11 record.rows := orderCheck_sound legal
      rw [rowRelabelingCheckFast_eq] at compared
      obtain ⟨comparison⟩ := (isomorphic_iff_orderIso sourceOrder targetOrder).mp
        (rowRelabelingCheck_sound compared)
      obtain ⟨toActual⟩ := actual sourceOrder
      let targetNatural : StrictOrder record.rows.length record.rows := widthEq.symm ▸ targetOrder
      let toTarget : @OrderIso (CategoryOrder targetNatural) (CategoryOrder targetOrder)
          targetNatural.toPartialOrder.toLE targetOrder.toPartialOrder.toLE :=
        rowOrderSizeIso widthEq targetNatural
      let toSource := @OrderIso.symm (CategoryOrder sourceOrder) (CategoryOrder targetOrder)
        sourceOrder.toPartialOrder.toLE targetOrder.toPartialOrder.toLE comparison
      let fromTarget := @OrderIso.trans (CategoryOrder targetOrder) (CategoryOrder sourceOrder)
        Q targetOrder.toPartialOrder.toLE sourceOrder.toPartialOrder.toLE inferInstance toSource toActual
      let combined := @OrderIso.trans (CategoryOrder targetNatural) (CategoryOrder targetOrder)
        Q targetNatural.toPartialOrder.toLE targetOrder.toPartialOrder.toLE inferInstance toTarget fromTarget
      exact record.source_ge_target_sub_one
        (List.all_eq_true.mp pilotFloorRows_checked record (pilotFloorRow_mem chosen))
        targetNatural weak diagram combined before after

#print axioms pilotFloorRows_checked
#print axioms source_ge_three_of_pilot_relabeling

end FiniteTopology.HighTarget
