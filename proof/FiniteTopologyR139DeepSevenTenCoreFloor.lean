module

public import FiniteTopologyLSWeakDeletionSharedMaximaFloor
public import FiniteTopologyModernDeepOrdinaryCore
public import FiniteTopologyModernThirteenDeepSevenSameThreeBeatNormalForm
import all FiniteTopologyModernThirteenDeepSevenSameThreeBeatNormalForm

@[expose] public section

namespace FiniteTopology.R139SharedMaxima

open Topology ObstructionStructure DeepEightSeedForms
open MarkedOrder.ThirteenDeepSevenSame

private theorem toOrdinaryPath {P : Type*} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : BeatDeletionPath s t) : OrdinaryBeatPath s t := by
  induction path with
  | done s => exact .done s
  | step p beat rest ih => exact .step p beat ih

theorem thirteen_deep_seven_ten_core_target_floor
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 13) {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (clean : NoBeat t) (coreSize : Nat.card t = 10) (x : P) (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) (before : OrderCategoryDepthAt P 2 2 7 2)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) : 5 ≤ b := by
  classical
  let full : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun y => ⟨y, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  let ordinaryPath := toOrdinaryPath path
  have profile := ordinaryPath.profile (before.of_orderIso full)
  have linked : orderComponentCount t = 1 :=
    ordinaryPath.components.symm.trans ((orderComponentCount_congr full).trans connected)
  have count : Fintype.card (↥t) = 10 :=
    Nat.card_eq_fintype_card.symm.trans coreSize
  letI : Nontrivial (↥t) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨start⟩ : Nonempty (↥t) := inferInstance
  letI : Nonempty (↥t) := ⟨start⟩
  have noIsolated := nontrivial_connected_no_isolated start
    ((orderComponentCount_eq_one_iff_connected start).mp linked)
  obtain ⟨r, low, high, ⟨geometry⟩⟩ := deep_ordinary_add_three_is_extremal
    t clean noIsolated (by decide : 2 ≤ 7) profile.1 count
    (firstCoverDenied_of_stable_depth_two profile)
  obtain ⟨ordered, shape⟩ := seedSevenChecked r high
  let seed := orderCheck_sound ordered
  let labels : CategoryOrder seed ≃o t := (seedOrderIso seed shape).symm.trans geometry.symm
  have shared : 5 ≤ r := by
    by_contra! less
    have firstCover := seven_seed_not_deep_below_five low (by omega) seed
    exact firstCoverDenied_of_stable_depth_two profile
      (firstCover.of_homeomorph (lowerSetHomeomorph (barycentricOrderIso labels.symm)))
  have countFinset : Nat.card t = t.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe t)
  have budget : Nat.card P ≤ t.card + 3 := by omega
  exact shared.trans
    (target_ordinary_ge_sharedMaxima_of_weakDeletion_of_extremal_beat_core_add_three
      path low high budget geometry.symm x weak after)

#print axioms thirteen_deep_seven_ten_core_target_floor

end FiniteTopology.R139SharedMaxima
