module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent19Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent19Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent19Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent19Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent19Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent19Pins070809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent19Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent19_coverage :
    checkRegrowthRoster [slice05Parent19] Slice05Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice05Parent19 Slice05Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice05Parent19_pin00_coverage, slice05Parent19_pin01_coverage, slice05Parent19_pin02_coverage, slice05Parent19_pin03_coverage, slice05Parent19_pin04_coverage, slice05Parent19_pin05_coverage, slice05Parent19_pin06_coverage, slice05Parent19_pin07_coverage, slice05Parent19_pin08_coverage, slice05Parent19_pin09_coverage, slice05Parent19_pin10_coverage, Bool.true_and]

#print axioms slice05Parent19_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
