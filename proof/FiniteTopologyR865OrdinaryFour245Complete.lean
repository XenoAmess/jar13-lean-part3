module

public import FiniteTopologyR865OrdinaryFour245Geometry00
public import FiniteTopologyR865OrdinaryFour245Geometry01
public import FiniteTopologyR865OrdinaryFour245Geometry02
public import FiniteTopologyR865OrdinaryFour245Geometry03
public import FiniteTopologyR865OrdinaryFour245Geometry04
public import FiniteTopologyR865OrdinaryFour245Geometry05
public import FiniteTopologyR865OrdinaryFour245Geometry06
public import FiniteTopologyR865OrdinaryFour245Geometry07
public import FiniteTopologyR865OrdinaryFour245Geometry08
public import FiniteTopologyR865OrdinaryFour245Geometry09
public import FiniteTopologyR865OrdinaryFour245Geometry10
public import FiniteTopologyR865OrdinaryFour245Geometry11
public import FiniteTopologyR865OrdinaryFour245Geometry12
public import FiniteTopologyR865OrdinaryFour245Geometry13
public import FiniteTopologyR865OrdinaryFour245Geometry14
public import FiniteTopologyR865OrdinaryFour245Geometry15

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open Topology ObstructionStructure SortedLayerCatalogue

universe u

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

private theorem types1 : pilotTypes 1 = [3, 15, 39, 43, 47, 63] := by
  decide +kernel

private theorem types2 : pilotTypes 2 = [3, 15, 63] := by
  decide +kernel

private theorem exists_checked_hint
    (pattern : Fin 3) (caps : List Nat) (size : caps.length = 5) (sorted : caps.Pairwise (· ≤ ·))
    (types : ∀ mask ∈ caps, mask ∈ pilotTypes pattern) :
    ∃ hints : PackedRelabelIndex, pilotRelabelMatches hints pattern caps = true := by
  cases caps with
  | nil => simp at size
  | cons left rest =>
    cases rest with
    | nil => simp at size
    | cons right tail =>
      have tailLength : tail.length = 3 := by
        simp only [List.length_cons] at size
        omega
      have leftType := types left (by simp)
      have rightType := types right (by simp)
      have leftLeRight := (List.pairwise_cons.mp sorted).1 right (List.mem_cons_self ..)
      have tailTypes (mask : Nat) (present : mask ∈ tail) : mask ∈ pilotTypes pattern :=
        types mask (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ present))
      obtain ⟨bound, tailSorted⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2
      have suffix : tail ∈ pilotCapsFrom (pilotTypes pattern) 3 right := by
        simpa only [tailLength] using mem_pilotCapsFrom tailTypes tailSorted bound
      have patterns : pattern = 0 ∨ pattern = 1 ∨ pattern = 2 := by
        have bound := pattern.isLt
        have value : pattern.val = 0 ∨ pattern.val = 1 ∨ pattern.val = 2 := by omega
        rcases value with value | value | value
        · exact Or.inl (Fin.ext value)
        · exact Or.inr (Or.inl (Fin.ext value))
        · exact Or.inr (Or.inr (Fin.ext value))
      rcases patterns with rfl | rfl | rfl
      · simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at leftType rightType
        rcases leftType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hints_p0x03y03, List.all_eq_true.mp verified_p0x03y03 tail suffix⟩
          · exact ⟨hints_p0x03y15, List.all_eq_true.mp verified_p0x03y15 tail suffix⟩
          · exact ⟨hints_p0x03y23, List.all_eq_true.mp verified_p0x03y23 tail suffix⟩
          · exact ⟨hints_p0x03y27, List.all_eq_true.mp verified_p0x03y27 tail suffix⟩
          · exact ⟨hints_p0x03y31, List.all_eq_true.mp verified_p0x03y31 tail suffix⟩
          · exact ⟨hints_p0x03y39, List.all_eq_true.mp verified_p0x03y39 tail suffix⟩
          · exact ⟨hints_p0x03y43, List.all_eq_true.mp verified_p0x03y43 tail suffix⟩
          · exact ⟨hints_p0x03y47, List.all_eq_true.mp verified_p0x03y47 tail suffix⟩
          · exact ⟨hints_p0x03y51, List.all_eq_true.mp verified_p0x03y51 tail suffix⟩
          · exact ⟨hints_p0x03y55, List.all_eq_true.mp verified_p0x03y55 tail suffix⟩
          · exact ⟨hints_p0x03y59, List.all_eq_true.mp verified_p0x03y59 tail suffix⟩
          · exact ⟨hints_p0x03y63, List.all_eq_true.mp verified_p0x03y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · exact ⟨hints_p0x15y15, List.all_eq_true.mp verified_p0x15y15 tail suffix⟩
          · exact ⟨hints_p0x15y23, List.all_eq_true.mp verified_p0x15y23 tail suffix⟩
          · exact ⟨hints_p0x15y27, List.all_eq_true.mp verified_p0x15y27 tail suffix⟩
          · exact ⟨hints_p0x15y31, List.all_eq_true.mp verified_p0x15y31 tail suffix⟩
          · exact ⟨hints_p0x15y39, List.all_eq_true.mp verified_p0x15y39 tail suffix⟩
          · exact ⟨hints_p0x15y43, List.all_eq_true.mp verified_p0x15y43 tail suffix⟩
          · exact ⟨hints_p0x15y47, List.all_eq_true.mp verified_p0x15y47 tail suffix⟩
          · exact ⟨hints_p0x15y51, List.all_eq_true.mp verified_p0x15y51 tail suffix⟩
          · exact ⟨hints_p0x15y55, List.all_eq_true.mp verified_p0x15y55 tail suffix⟩
          · exact ⟨hints_p0x15y59, List.all_eq_true.mp verified_p0x15y59 tail suffix⟩
          · exact ⟨hints_p0x15y63, List.all_eq_true.mp verified_p0x15y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact ⟨hints_p0x23y23, List.all_eq_true.mp verified_p0x23y23 tail suffix⟩
          · exact ⟨hints_p0x23y27, List.all_eq_true.mp verified_p0x23y27 tail suffix⟩
          · exact ⟨hints_p0x23y31, List.all_eq_true.mp verified_p0x23y31 tail suffix⟩
          · exact ⟨hints_p0x23y39, List.all_eq_true.mp verified_p0x23y39 tail suffix⟩
          · exact ⟨hints_p0x23y43, List.all_eq_true.mp verified_p0x23y43 tail suffix⟩
          · exact ⟨hints_p0x23y47, List.all_eq_true.mp verified_p0x23y47 tail suffix⟩
          · exact ⟨hints_p0x23y51, List.all_eq_true.mp verified_p0x23y51 tail suffix⟩
          · exact ⟨hints_p0x23y55, List.all_eq_true.mp verified_p0x23y55 tail suffix⟩
          · exact ⟨hints_p0x23y59, List.all_eq_true.mp verified_p0x23y59 tail suffix⟩
          · exact ⟨hints_p0x23y63, List.all_eq_true.mp verified_p0x23y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x27y27, List.all_eq_true.mp verified_p0x27y27 tail suffix⟩
          · exact ⟨hints_p0x27y31, List.all_eq_true.mp verified_p0x27y31 tail suffix⟩
          · exact ⟨hints_p0x27y39, List.all_eq_true.mp verified_p0x27y39 tail suffix⟩
          · exact ⟨hints_p0x27y43, List.all_eq_true.mp verified_p0x27y43 tail suffix⟩
          · exact ⟨hints_p0x27y47, List.all_eq_true.mp verified_p0x27y47 tail suffix⟩
          · exact ⟨hints_p0x27y51, List.all_eq_true.mp verified_p0x27y51 tail suffix⟩
          · exact ⟨hints_p0x27y55, List.all_eq_true.mp verified_p0x27y55 tail suffix⟩
          · exact ⟨hints_p0x27y59, List.all_eq_true.mp verified_p0x27y59 tail suffix⟩
          · exact ⟨hints_p0x27y63, List.all_eq_true.mp verified_p0x27y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x31y31, List.all_eq_true.mp verified_p0x31y31 tail suffix⟩
          · exact ⟨hints_p0x31y39, List.all_eq_true.mp verified_p0x31y39 tail suffix⟩
          · exact ⟨hints_p0x31y43, List.all_eq_true.mp verified_p0x31y43 tail suffix⟩
          · exact ⟨hints_p0x31y47, List.all_eq_true.mp verified_p0x31y47 tail suffix⟩
          · exact ⟨hints_p0x31y51, List.all_eq_true.mp verified_p0x31y51 tail suffix⟩
          · exact ⟨hints_p0x31y55, List.all_eq_true.mp verified_p0x31y55 tail suffix⟩
          · exact ⟨hints_p0x31y59, List.all_eq_true.mp verified_p0x31y59 tail suffix⟩
          · exact ⟨hints_p0x31y63, List.all_eq_true.mp verified_p0x31y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x39y39, List.all_eq_true.mp verified_p0x39y39 tail suffix⟩
          · exact ⟨hints_p0x39y43, List.all_eq_true.mp verified_p0x39y43 tail suffix⟩
          · exact ⟨hints_p0x39y47, List.all_eq_true.mp verified_p0x39y47 tail suffix⟩
          · exact ⟨hints_p0x39y51, List.all_eq_true.mp verified_p0x39y51 tail suffix⟩
          · exact ⟨hints_p0x39y55, List.all_eq_true.mp verified_p0x39y55 tail suffix⟩
          · exact ⟨hints_p0x39y59, List.all_eq_true.mp verified_p0x39y59 tail suffix⟩
          · exact ⟨hints_p0x39y63, List.all_eq_true.mp verified_p0x39y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x43y43, List.all_eq_true.mp verified_p0x43y43 tail suffix⟩
          · exact ⟨hints_p0x43y47, List.all_eq_true.mp verified_p0x43y47 tail suffix⟩
          · exact ⟨hints_p0x43y51, List.all_eq_true.mp verified_p0x43y51 tail suffix⟩
          · exact ⟨hints_p0x43y55, List.all_eq_true.mp verified_p0x43y55 tail suffix⟩
          · exact ⟨hints_p0x43y59, List.all_eq_true.mp verified_p0x43y59 tail suffix⟩
          · exact ⟨hints_p0x43y63, List.all_eq_true.mp verified_p0x43y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x47y47, List.all_eq_true.mp verified_p0x47y47 tail suffix⟩
          · exact ⟨hints_p0x47y51, List.all_eq_true.mp verified_p0x47y51 tail suffix⟩
          · exact ⟨hints_p0x47y55, List.all_eq_true.mp verified_p0x47y55 tail suffix⟩
          · exact ⟨hints_p0x47y59, List.all_eq_true.mp verified_p0x47y59 tail suffix⟩
          · exact ⟨hints_p0x47y63, List.all_eq_true.mp verified_p0x47y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x51y51, List.all_eq_true.mp verified_p0x51y51 tail suffix⟩
          · exact ⟨hints_p0x51y55, List.all_eq_true.mp verified_p0x51y55 tail suffix⟩
          · exact ⟨hints_p0x51y59, List.all_eq_true.mp verified_p0x51y59 tail suffix⟩
          · exact ⟨hints_p0x51y63, List.all_eq_true.mp verified_p0x51y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x55y55, List.all_eq_true.mp verified_p0x55y55 tail suffix⟩
          · exact ⟨hints_p0x55y59, List.all_eq_true.mp verified_p0x55y59 tail suffix⟩
          · exact ⟨hints_p0x55y63, List.all_eq_true.mp verified_p0x55y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x59y59, List.all_eq_true.mp verified_p0x59y59 tail suffix⟩
          · exact ⟨hints_p0x59y63, List.all_eq_true.mp verified_p0x59y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p0x63y63, List.all_eq_true.mp verified_p0x63y63 tail suffix⟩
      · simp only [types1, List.mem_cons, List.not_mem_nil, or_false] at leftType rightType
        rcases leftType with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hints_p1x03y03, List.all_eq_true.mp verified_p1x03y03 tail suffix⟩
          · exact ⟨hints_p1x03y15, List.all_eq_true.mp verified_p1x03y15 tail suffix⟩
          · exact ⟨hints_p1x03y39, List.all_eq_true.mp verified_p1x03y39 tail suffix⟩
          · exact ⟨hints_p1x03y43, List.all_eq_true.mp verified_p1x03y43 tail suffix⟩
          · exact ⟨hints_p1x03y47, List.all_eq_true.mp verified_p1x03y47 tail suffix⟩
          · exact ⟨hints_p1x03y63, List.all_eq_true.mp verified_p1x03y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · exact ⟨hints_p1x15y15, List.all_eq_true.mp verified_p1x15y15 tail suffix⟩
          · exact ⟨hints_p1x15y39, List.all_eq_true.mp verified_p1x15y39 tail suffix⟩
          · exact ⟨hints_p1x15y43, List.all_eq_true.mp verified_p1x15y43 tail suffix⟩
          · exact ⟨hints_p1x15y47, List.all_eq_true.mp verified_p1x15y47 tail suffix⟩
          · exact ⟨hints_p1x15y63, List.all_eq_true.mp verified_p1x15y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact ⟨hints_p1x39y39, List.all_eq_true.mp verified_p1x39y39 tail suffix⟩
          · exact ⟨hints_p1x39y43, List.all_eq_true.mp verified_p1x39y43 tail suffix⟩
          · exact ⟨hints_p1x39y47, List.all_eq_true.mp verified_p1x39y47 tail suffix⟩
          · exact ⟨hints_p1x39y63, List.all_eq_true.mp verified_p1x39y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · exact ⟨hints_p1x43y43, List.all_eq_true.mp verified_p1x43y43 tail suffix⟩
          · exact ⟨hints_p1x43y47, List.all_eq_true.mp verified_p1x43y47 tail suffix⟩
          · exact ⟨hints_p1x43y63, List.all_eq_true.mp verified_p1x43y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p1x47y47, List.all_eq_true.mp verified_p1x47y47 tail suffix⟩
          · exact ⟨hints_p1x47y63, List.all_eq_true.mp verified_p1x47y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨hints_p1x63y63, List.all_eq_true.mp verified_p1x63y63 tail suffix⟩
      · simp only [types2, List.mem_cons, List.not_mem_nil, or_false] at leftType rightType
        rcases leftType with rfl | rfl | rfl
        · rcases rightType with rfl | rfl | rfl
          · exact ⟨hints_p2x03y03, List.all_eq_true.mp verified_p2x03y03 tail suffix⟩
          · exact ⟨hints_p2x03y15, List.all_eq_true.mp verified_p2x03y15 tail suffix⟩
          · exact ⟨hints_p2x03y63, List.all_eq_true.mp verified_p2x03y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl
          · omega
          · exact ⟨hints_p2x15y15, List.all_eq_true.mp verified_p2x15y15 tail suffix⟩
          · exact ⟨hints_p2x15y63, List.all_eq_true.mp verified_p2x15y63 tail suffix⟩
        · rcases rightType with rfl | rfl | rfl
          · omega
          · omega
          · exact ⟨hints_p2x63y63, List.all_eq_true.mp verified_p2x63y63 tail suffix⟩


/-- The checked 245 geometry and typed historical row floors apply to
every actual category-four retract of this shape. -/
theorem ordinary_four_245_retract_floor
    {P Q : Type u} [PartialOrder P] [Finite P] [PartialOrder Q] [Fintype Q] {x : P}
    (weak : IsWeakPoint x) (_connected : orderComponentCount P = 1)
    (diagram : WeakDeletionOrderRetract x Q) (core : NoBeat Q)
    (mins : (minima Q).card = 2) (mids : (middle Q).card = 4) (maxs : (maxima Q).card = 5)
    (noIsolated : ∀ q : Q, ¬ (IsMin q ∧ IsMax q))
    {a : Nat} (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  obtain ⟨pattern, caps, size, sorted, types, eligible, labelled⟩ :=
    exists_pilot_encoding core mins mids maxs noIsolated
  obtain ⟨hints, matched⟩ := exists_checked_hint pattern caps size sorted types
  exact source_ge_three_of_pilot_relabeling matched eligible weak diagram labelled before after

#print axioms ordinary_four_245_retract_floor

end FiniteTopology.HighTarget.R865OrdinaryFour245
