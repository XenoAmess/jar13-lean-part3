module

public import FiniteTopologyModernThirteenDeepSevenSameCoreGeometry
public import FiniteTopologyDeepEightElevenSeedForms
public import FiniteTopologyLSDepthTwoExtremalCategories
public import FiniteTopologyDeepEightLastInsertion
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology ObstructionStructure DeepEightSeedForms
set_option linter.style.haveILetI false
set_option maxHeartbeats 0
set_option maxRecDepth 24000

private theorem seedSevenChecked (r : Nat) (bound : r ≤ 7) :
    orderCheck 10 (rowsForSeed 7 r) = true ∧ shapeForSeed 7 r = true := by
  interval_cases r <;> decide +kernel

private def embedSeven : Fin 10 → Fin 11 := Fin.castSucc
private def retractSeven : Fin 11 → Fin 10 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9]

theorem seven_seed_not_deep_below_five {r : Nat} (small : 2 ≤ r) (bound : r ≤ 4)
    (ord : StrictOrder 10 (rowsForSeed 7 r)) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision (CategoryOrder ord))) 2 := by
  let big := orderCheck_sound (seedRowsChecked r (by omega)).1
  have forward : ∀ x y : Fin 10, leEncoded (rowsForSeed 7 r) x.val y.val = true →
      leEncoded (rowsForSeed 8 r) (embedSeven x).val (embedSeven y).val = true := by
    interval_cases r <;> decide +kernel
  have backward : ∀ x y : Fin 11, leEncoded (rowsForSeed 8 r) x.val y.val = true →
      leEncoded (rowsForSeed 7 r) (retractSeven x).val (retractSeven y).val = true := by
    interval_cases r <;> decide +kernel
  let f : CategoryOrder ord →o CategoryOrder big :=
    ⟨embedSeven, fun x y h => (leEncoded_iff big (embedSeven x) (embedSeven y)).mp
      (forward x y ((leEncoded_iff ord x y).mpr h))⟩
  let g : CategoryOrder big →o CategoryOrder ord :=
    ⟨retractSeven, fun x y h => (leEncoded_iff ord (retractSeven x) (retractSeven y)).mp
      (backward x y ((leEncoded_iff big x y).mpr h))⟩
  have fixed : ∀ x : Fin 10, retractSeven (embedSeven x) = x := by decide +kernel
  have fixedOrder : g.comp f = OrderHom.id := DFunLike.ext _ _ fun x => fixed x
  have fixedChains : (barycentricMap g).comp (barycentricMap f) = OrderHom.id := by
    rw [← barycentricMap_comp, fixedOrder, barycentricMap_id]
  apply (seed_not_deep_below_five small bound big).of_retraction
    (WithLowerSet.map (barycentricMap f)) (WithLowerSet.map (barycentricMap g))
  ext x
  exact DFunLike.congr_fun fixedChains x

theorem three_beat_normal_form (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M 7 2 7 1)
    (irreducible : NoSameColorBeat (fun p : M.Point => p = M.mark))
    (x : M.Point) (first : UpBeat x ∨ DownBeat x)
    (y : {p : M.Point // p ≠ x}) (second : UpBeat y ∨ DownBeat y)
    (z : {p : {q : M.Point // q ≠ x} // p ≠ y}) (third : UpBeat z ∨ DownBeat z) :
    ∃ r : Nat, 5 ≤ r ∧ r ≤ 7 ∧
      ∃ d₁ ∈ beatInsertionDescriptors 10 (rowsForSeed 7 r),
      ∃ d₂ ∈ beatInsertionDescriptors 11 (appendDownUp 10 (rowsForSeed 7 r) d₁),
      ∃ w : Fin 12,
      ∃ d₃ ∈ beatInsertionDescriptorsAt 12
        (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) d₁) d₂) w,
      ∃ ord : StrictOrder 13
        (appendDownUp 12 (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) d₁) d₂) d₃),
      ∃ label : CategoryOrder ord ≃o M.Point, label w.castSucc = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  let Q := {p : M.Point // p ≠ x}
  let R := {p : Q // p ≠ y}
  let S := {p : R // p ≠ z}
  have qSize : Nat.card Q = 12 := by
    have step : Nat.card Q + 1 = Nat.card M.Point := deleteNatCard_add_one x
    omega
  have rSize : Nat.card R = 11 := by
    have step : Nat.card R + 1 = Nat.card Q := deleteNatCard_add_one y
    omega
  have sSize : Nat.card S = 10 := by
    have step : Nat.card S + 1 = Nat.card R := deleteNatCard_add_one z
    omega
  have notMarked : M.mark ≠ x := fun same => actual.mark_nonbeat M (same.symm ▸ first)
  have dominated : BeatDominatedBy x M.mark := by
    have someDominator : ∃ d, BeatDominatedBy x d := by
      rcases first with ⟨d, side, least⟩ | ⟨d, side, greatest⟩
      · exact ⟨d, Or.inl ⟨side, least⟩⟩
      · exact ⟨d, Or.inr ⟨side, greatest⟩⟩
    obtain ⟨d, chosen⟩ := someDominator
    exact irreducible_beat_dominator_eq_mark M actual irreducible chosen ▸ chosen
  obtain ⟨_, _, linked, chain⟩ := actual
  obtain ⟨_, source, _⟩ := chain.holds
  have profileQ : OrderCategoryDepthAt Q 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion first).mp source
  have profileR : OrderCategoryDepthAt R 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion second).mp profileQ
  have profileS : OrderCategoryDepthAt S 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion third).mp profileR
  have linkedQ : orderComponentCount Q = 1 := (orderComponentCount_beatFold first).symm.trans linked
  have linkedR : orderComponentCount R = 1 := (orderComponentCount_beatFold second).symm.trans linkedQ
  have linkedS : orderComponentCount S = 1 := (orderComponentCount_beatFold third).symm.trans linkedR
  have noBeatS : NoBeat S := by
    by_contra h
    simp only [NoBeat, not_forall, not_and_or, not_not] at h
    obtain ⟨v, fold⟩ := h
    let U := {p : S // p ≠ v}
    have profileU : OrderCategoryDepthAt U 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion fold).mp profileS
    have linkedU : orderComponentCount U = 1 := (orderComponentCount_beatFold fold).symm.trans linkedS
    obtain ⟨_, _, _, _, _, low, high, _⟩ :=
      deep_ordinary_beat_core_at_least_add_three (by decide) (by decide) linkedU profileU
    have drop : Nat.card U + 1 = Nat.card S := deleteNatCard_add_one v
    rw [Nat.card_eq_fintype_card (α := U)] at drop
    omega
  letI : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨start⟩ : Nonempty S := inferInstance
  letI : Nonempty S := ⟨start⟩
  have noIsolates := nontrivial_connected_no_isolated start
    ((orderComponentCount_eq_one_iff_connected start).mp linkedS)
  have sz : Fintype.card S = 10 := Nat.card_eq_fintype_card.symm.trans sSize
  obtain ⟨r, low, high, ⟨geometry⟩⟩ := deep_ordinary_add_three_is_extremal
    S noBeatS noIsolates (by decide) profileS.1 sz (firstCoverDenied_of_stable_depth_two profileS)
  obtain ⟨ordered, shape⟩ := seedSevenChecked r high
  let seed := orderCheck_sound ordered
  let lab : CategoryOrder seed ≃o S := (seedOrderIso seed shape).symm.trans geometry.symm
  have five : 5 ≤ r := by
    by_contra! small
    have firstCover := seven_seed_not_deep_below_five low (by omega) seed
    exact firstCoverDenied_of_stable_depth_two profileS
      (firstCover.of_homeomorph (lowerSetHomeomorph (barycentricOrderIso lab.symm)))
  let restoreZ := encodePinnedDownUp seed z lab
  let restoreY := encodePinnedDownUp restoreZ.order y restoreZ.iso
  let restoreX := encodePinnedDownUp restoreY.order x restoreY.iso
  let w := restoreY.iso.symm ⟨M.mark, notMarked⟩
  have fixed : restoreY.iso w = ⟨M.mark, notMarked⟩ := restoreY.iso.apply_symm_apply _
  have anchored : restoreX.descriptor ∈ beatInsertionDescriptorsAt 12
      (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) restoreZ.descriptor) restoreY.descriptor) w := by
    apply restoreX.mem_beatInsertionDescriptorsAt w
    rw [fixed]
    exact dominated
  exact ⟨r, five, high, restoreZ.descriptor, restoreZ.mem_beatInsertionDescriptors third,
    restoreY.descriptor, restoreY.mem_beatInsertionDescriptors second, w, restoreX.descriptor, anchored,
    restoreX.order, restoreX.iso, (restoreX.old w).trans (congrArg Subtype.val fixed)⟩

#print axioms seven_seed_not_deep_below_five
#print axioms three_beat_normal_form

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

