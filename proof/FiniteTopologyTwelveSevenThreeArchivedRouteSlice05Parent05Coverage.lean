module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent05Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent05Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent05Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent05Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent05Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent05Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent05Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent05_coverage :
    checkRegrowthRoster [slice05Parent05] Slice05Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice05Parent05 Slice05Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice05Parent05_pin00_coverage, slice05Parent05_pin01_coverage, slice05Parent05_pin02_coverage, slice05Parent05_pin03_coverage, slice05Parent05_pin04_coverage, slice05Parent05_pin05_coverage, slice05Parent05_pin06_coverage, slice05Parent05_pin07_coverage, slice05Parent05_pin08_coverage, slice05Parent05_pin09_coverage, slice05Parent05_pin10_coverage, Bool.true_and]

#print axioms slice05Parent05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
