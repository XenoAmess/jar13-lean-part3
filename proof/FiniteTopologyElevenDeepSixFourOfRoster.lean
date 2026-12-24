module

public import FiniteTopologyElevenDeepSixFourTenCoreFloor

@[expose] public section

namespace FiniteTopology.MarkedOrder.T11DeepSixFour

open Topology
open TwelveOrdinarySixFour.Seed (InSeedRoster)

/-- The original ten-point list is the sole finite source-coverage input. -/
def TenCoreRosterComplete : Prop :=
  ∀ {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P],
    Nat.card P = 10 → NoBeat P → orderComponentCount P = 1 →
    OrderCategoryDepthAt P 2 2 6 2 → InSeedRoster P

/-- At eleven points a strict marked drop from deep ordinary six cannot
have a survivor of ordinary category below five. -/
theorem eleven_deep_six_target_floor_of_roster
    (roster : TenCoreRosterComplete)
    (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 11) {b j : Nat} (drop : b < 6)
    (actual : HasAtlasProfile M 6 2 b j) : 5 ≤ b := by
  obtain ⟨_, _, after⟩ := actual.2.choose_spec.2.holds
  exact eleven_deep_six_target_floor_of_core_floors M size actual
    (fun path clean width linked profile =>
      nine_point_core_target_floor path clean width linked profile M.mark after.1.1)
    (fun y beat clean width linked profile =>
      ten_point_core_target_floor_of_roster M drop actual y beat clean
        (roster width clean linked profile))

theorem no_eleven_deep_six_to_four_of_roster
    (roster : TenCoreRosterComplete)
    {M : MarkedOrder.{0}} [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 11) {j : Nat} (actual : HasAtlasProfile M 6 2 4 j) : False :=
  (by decide : ¬ 5 ≤ 4) (eleven_deep_six_target_floor_of_roster roster M size (by decide) actual)

#print axioms eleven_deep_six_target_floor_of_roster
#print axioms no_eleven_deep_six_to_four_of_roster

end FiniteTopology.MarkedOrder.T11DeepSixFour
