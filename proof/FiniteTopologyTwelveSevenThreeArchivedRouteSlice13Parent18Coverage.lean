module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent18Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent18Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent18Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent18Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent18Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent18Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent18Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent18_coverage :
    checkRegrowthRoster [slice13Parent18] Slice13Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice13Parent18 Slice13Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice13Parent18_pin00_coverage, slice13Parent18_pin01_coverage, slice13Parent18_pin02_coverage, slice13Parent18_pin03_coverage, slice13Parent18_pin04_coverage, slice13Parent18_pin05_coverage, slice13Parent18_pin06_coverage, slice13Parent18_pin07_coverage, slice13Parent18_pin08_coverage, slice13Parent18_pin09_coverage, slice13Parent18_pin10_coverage, Bool.true_and]

#print axioms slice13Parent18_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
