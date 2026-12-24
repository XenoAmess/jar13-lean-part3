module

public import FiniteTopologyModernTwelveShallowEightExact
public import FiniteTopologyMarkedAtlasPredecessor

@[expose] public section

namespace FiniteTopology.DeepEightStrictDrop

open Topology MarkedOrder

/-- A strict final ordinary drop cannot delete an ordinary beat point. -/
theorem mark_not_beat (M : MarkedOrder.{0}) [Finite M.Point] {b j : Nat}
    (lower : b < 8) (profile : HasAtlasProfile M 8 2 b j) :
    ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  obtain ⟨_,_,_,ends⟩ := profile
  obtain ⟨_,before,after⟩ := ends.holds
  intro beats
  have same := (orderCategoryDepthAt_iff_of_beatDeletion beats).mp before
  exact same.1.2 b lower after.1.1

/-- The known twelve-point sharp canonical source is shallow for each of the
three ordinary endpoints, regardless of the proposed target subdivision depth. -/
theorem no_twelve (slot : Fin 3) (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {afterDepth : Nat} :
    ¬ HasAtlasProfile M 8 2 (slot.val + 5) afterDepth := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  have lower : slot.val + 5 < 8 := by have := slot.isLt; omega
  rintro ⟨_,_,connected,profile⟩
  obtain ⟨weak,before,after⟩ := profile.holds
  obtain ⟨iso,pin⟩ := strict_weakDeletion_add_four_marked_orderIso_canonical
    weak M.mark ((orderComponentCount_eq_one_iff_connected M.mark).mp connected)
    (by decide) lower before.1 after.1 (by omega)
  let equivalent := (ShallowEight.labeling slot).symm.trans iso
  have marked : equivalent (Fin.last 11) = M.mark := by
    change iso ((ShallowEight.labeling slot).symm (Fin.last 11)) = M.mark
    rw [← ShallowEight.labeling_mark slot, (ShallowEight.labeling slot).symm_apply_apply, pin]
  have shallow := (ShallowEight.each_row_realized slot).of_orderIso (N := M) equivalent marked
  obtain ⟨_,_,_,shallowEnds⟩ := shallow
  obtain ⟨_,_,one,first⟩ := shallowEnds.holds.2.1
  obtain ⟨_,_,two,second⟩ := before
  have agrees : leastStableSubdivisionDepth one = leastStableSubdivisionDepth two := rfl
  omega

/-- All thirteen-point representatives in the three strict drop families are
irreducible with respect to the marked fold relation. -/
theorem actual_irreducible (slot : Fin 3) (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 13) {j : Nat}
    (actual : HasAtlasProfile M 8 2 (slot.val + 5) j) :
    NoSameColorBeat (fun z : M.Point => z = M.mark) :=
  atlas_irreducible_of_missing_predecessor (fun K _ card => no_twelve slot K card) M size actual

#print axioms mark_not_beat
#print axioms no_twelve
#print axioms actual_irreducible

end FiniteTopology.DeepEightStrictDrop
