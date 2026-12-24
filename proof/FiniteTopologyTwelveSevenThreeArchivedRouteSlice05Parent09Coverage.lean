module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent09Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent09Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent09Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent09Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent09Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent09Pins070809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent09Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent09_coverage :
    checkRegrowthRoster [slice05Parent09] Slice05Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice05Parent09 Slice05Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice05Parent09_pin00_coverage, slice05Parent09_pin01_coverage, slice05Parent09_pin02_coverage, slice05Parent09_pin03_coverage, slice05Parent09_pin04_coverage, slice05Parent09_pin05_coverage, slice05Parent09_pin06_coverage, slice05Parent09_pin07_coverage, slice05Parent09_pin08_coverage, slice05Parent09_pin09_coverage, slice05Parent09_pin10_coverage, Bool.true_and]

#print axioms slice05Parent09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
