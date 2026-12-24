module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent14Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent14Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent14Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent14Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent14Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent14Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent14Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent14_coverage :
    checkRegrowthRoster [slice05Parent14] Slice05Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice05Parent14 Slice05Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice05Parent14_pin00_coverage, slice05Parent14_pin01_coverage, slice05Parent14_pin02_coverage, slice05Parent14_pin03_coverage, slice05Parent14_pin04_coverage, slice05Parent14_pin05_coverage, slice05Parent14_pin06_coverage, slice05Parent14_pin07_coverage, slice05Parent14_pin08_coverage, slice05Parent14_pin09_coverage, slice05Parent14_pin10_coverage, Bool.true_and]

#print axioms slice05Parent14_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
