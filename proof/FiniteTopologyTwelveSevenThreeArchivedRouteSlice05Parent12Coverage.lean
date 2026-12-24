module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent12Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent12Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent12Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent12Pins0304050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent12Pins080910

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent12_coverage :
    checkRegrowthRoster [slice05Parent12] Slice05Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice05Parent12 Slice05Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice05Parent12_pin00_coverage, slice05Parent12_pin01_coverage, slice05Parent12_pin02_coverage, slice05Parent12_pin03_coverage, slice05Parent12_pin04_coverage, slice05Parent12_pin05_coverage, slice05Parent12_pin06_coverage, slice05Parent12_pin07_coverage, slice05Parent12_pin08_coverage, slice05Parent12_pin09_coverage, slice05Parent12_pin10_coverage, Bool.true_and]

#print axioms slice05Parent12_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
