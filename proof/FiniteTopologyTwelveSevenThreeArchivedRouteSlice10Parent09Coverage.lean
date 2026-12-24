module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent09Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent09Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent09Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent09Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent09Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent09Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent09Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent09_coverage :
    checkRegrowthRoster [slice10Parent09] Slice10Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice10Parent09 Slice10Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice10Parent09_pin00_coverage, slice10Parent09_pin01_coverage, slice10Parent09_pin02_coverage, slice10Parent09_pin03_coverage, slice10Parent09_pin04_coverage, slice10Parent09_pin05_coverage, slice10Parent09_pin06_coverage, slice10Parent09_pin07_coverage, slice10Parent09_pin08_coverage, slice10Parent09_pin09_coverage, slice10Parent09_pin10_coverage, Bool.true_and]

#print axioms slice10Parent09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
