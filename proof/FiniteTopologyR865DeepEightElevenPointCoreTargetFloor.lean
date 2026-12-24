module

public import FiniteTopologyR865DeepEightTightCorePadding
public import FiniteTopologyR865DeepEightPriorFloorSeed5
public import FiniteTopologyR865DeepEightPriorFloorSeed6
public import FiniteTopologyR865DeepEightPriorFloorSeed7
public import FiniteTopologyR865DeepEightPriorFloorSeed8

@[expose] public section
namespace FiniteTopology.WeakTwoThirteenEightDeep
open MarkedOrder Topology DeepEightSeedForms DeepEightCatalogue

/-- A thirteen-point deep ordinary-eight source with an eleven-point beat
core cannot have ordinary target category below five. -/
theorem target_floor_of_original_eleven_point_core
    (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 13) {t : Finset M.Point}
    (path : BeatDeletionPath Finset.univ t) (terminal : NoBeat t) (width : t.card = 11)
    {b j : Nat} (dropOrdinary : b < 8) (actual : HasAtlasProfile M 8 2 b j) :
    5 ≤ b := by
  classical
  obtain ⟨points, survivor, connected, endpoints⟩ := actual
  obtain ⟨_, before, _⟩ := endpoints.holds
  obtain ⟨degree, atLeast, atMost, row, grown, order, mark, label, pin⟩ :=
    original_deep_eight_two_padding_source size path terminal width connected before M.mark
  change row ∈ (beatPaddingRows 11 (rowsForSeed 8 degree) 1).flatMap (emittedBeatRows 12) at grown
  obtain ⟨mid, reached, final⟩ := List.mem_flatMap.mp grown
  change row ∈ (beatInsertionDescriptors 12 mid).map (appendDownUp 12 mid) at final
  obtain ⟨last, lastAllowed, rfl⟩ := List.mem_map.mp final
  have input : mid ∈ emittedBeatRows 11 (rowsForSeed 8 degree) := by
    simpa only [beatPaddingRows, Nat.add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      using reached
  unfold emittedBeatRows at input
  obtain ⟨first, firstAllowed, rfl⟩ := List.mem_map.mp input
  let _ : Finite (ofRows order mark).Point := inferInstanceAs (Finite (Fin 13))
  have pinBack : label.symm M.mark = mark :=
    label.injective ((label.apply_symm_apply _).trans pin.symm)
  have carried := HasAtlasProfile.of_orderIso (M := M) (N := ofRows order mark) label.symm pinBack
    ⟨points, survivor, connected, endpoints⟩
  have which : degree = 5 ∨ degree = 6 ∨ degree = 7 ∨ degree = 8 := by omega
  rcases which with rfl | rfl | rfl | rfl
  · exact PriorFloorSeed5.floor_of_two_insertions firstAllowed lastAllowed order mark dropOrdinary carried
  · exact PriorFloorSeed6.floor_of_two_insertions firstAllowed lastAllowed order mark dropOrdinary carried
  · exact PriorFloorSeed7.floor_of_two_insertions firstAllowed lastAllowed order mark dropOrdinary carried
  · exact PriorFloorSeed8.floor_of_two_insertions firstAllowed lastAllowed order mark dropOrdinary carried

#print axioms target_floor_of_original_eleven_point_core

end FiniteTopology.WeakTwoThirteenEightDeep
