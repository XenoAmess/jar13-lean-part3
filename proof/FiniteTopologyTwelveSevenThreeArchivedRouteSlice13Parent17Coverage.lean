module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent17Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent17Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent17Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent17Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent17Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent17Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent17Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent17_coverage :
    checkRegrowthRoster [slice13Parent17] Slice13Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice13Parent17 Slice13Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice13Parent17_pin00_coverage, slice13Parent17_pin01_coverage, slice13Parent17_pin02_coverage, slice13Parent17_pin03_coverage, slice13Parent17_pin04_coverage, slice13Parent17_pin05_coverage, slice13Parent17_pin06_coverage, slice13Parent17_pin07_coverage, slice13Parent17_pin08_coverage, slice13Parent17_pin09_coverage, slice13Parent17_pin10_coverage, Bool.true_and]

#print axioms slice13Parent17_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
