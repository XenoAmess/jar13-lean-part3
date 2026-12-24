module

public import FiniteTopologyModernTwelveDeepSevenSplitCenters
public import FiniteTopologyModernShallowSevenSeeds

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder

open Topology ObstructionStructure DeepEightSeedForms

theorem twelve_deep_seven_deep_seed_after_two_beats (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j)
    (y : M.Point) (first : UpBeat y ∨ DownBeat y)
    (z : {p : M.Point // p ≠ y}) (second : UpBeat z ∨ DownBeat z) :
    ∃ r : Nat, 5 ≤ r ∧ r ≤ 7 ∧
      ∃ order : StrictOrder 10 (rowsForSeed 7 r),
        Nonempty (CategoryOrder order ≃o {p : {p : M.Point // p ≠ y} // p ≠ z}) := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  let Q := {p : M.Point // p ≠ y}
  let R := {p : Q // p ≠ z}
  have countQ : Nat.card Q = 11 := by
    have count : Nat.card Q + 1 = Nat.card M.Point := deleteNatCard_add_one y
    omega
  have countR : Nat.card R = 10 := by
    have count : Nat.card R + 1 = Nat.card Q := deleteNatCard_add_one z
    omega
  obtain ⟨_,_,connected,ends⟩ := actual
  have positive := ends.holds.2.1
  have parent := (orderCategoryDepthAt_iff_of_beatDeletion first).mp positive
  have profile := (orderCategoryDepthAt_iff_of_beatDeletion second).mp parent
  have connectedQ : orderComponentCount Q = 1 := (orderComponentCount_beatFold first).symm.trans connected
  have connectedR : orderComponentCount R = 1 := (orderComponentCount_beatFold second).symm.trans connectedQ
  have clean : NoBeat R := by
    by_contra further
    simp only [NoBeat, not_forall, not_and_or, not_not] at further
    obtain ⟨u,beat⟩ := further
    let U := {p : R // p ≠ u}
    have smaller := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp profile
    have linked := (orderComponentCount_beatFold beat).symm.trans connectedR
    obtain ⟨_,_,_,_,_,minimum,maximum,_⟩ :=
      deep_ordinary_beat_core_at_least_add_three (by decide) (by decide) linked smaller
    have count : Nat.card U + 1 = Nat.card R := deleteNatCard_add_one u
    rw [countR] at count
    have nine : Nat.card U = 9 := Nat.succ.inj (show (Nat.card U).succ = (9 : Nat).succ from count)
    have actualNine : Fintype.card U = 9 :=
      (Nat.card_eq_fintype_card (α := U)).symm.trans nine
    have ten : 10 ≤ Fintype.card U := minimum.trans maximum
    exact (by decide : ¬ (10 ≤ 9)) (actualNine ▸ ten)
  letI : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨point⟩ : Nonempty R := inferInstance
  have noIso := nontrivial_connected_no_isolated point
    ((orderComponentCount_eq_one_iff_connected point).mp connectedR)
  have exactSize : Fintype.card R = 10 := Nat.card_eq_fintype_card.symm.trans countR
  obtain ⟨r,low,high,⟨labels⟩⟩ := deep_ordinary_add_three_is_extremal R clean noIso (by decide)
    profile.1 exactSize (firstCoverDenied_of_stable_depth_two profile)
  obtain ⟨strict, shape⟩ : orderCheck 10 (rowsForSeed 7 r) = true ∧ shapeForSeed 7 r = true := by
    interval_cases r <;> decide +kernel
  let rowOrder : StrictOrder 10 (rowsForSeed 7 r) := orderCheck_sound strict
  let iso : CategoryOrder rowOrder ≃o R := (seedOrderIso rowOrder shape).symm.trans labels.symm
  have large : 5 ≤ r := by
    by_contra! small
    have cover := TwelveDeepSevenSame.firstCover_seven_seed_below_five low (by omega) rowOrder
    exact (firstCoverDenied_of_stable_depth_two profile)
      (cover.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr iso.symm 1)))
  exact ⟨r,large,high,rowOrder,⟨iso⟩⟩

#print axioms twelve_deep_seven_deep_seed_after_two_beats

end FiniteTopology.MarkedOrder
