module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent11Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent11Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent11Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent11Pins030405060708
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent11Pins0910

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent11_coverage :
    checkRegrowthRoster [slice05Parent11] Slice05Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice05Parent11 Slice05Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice05Parent11_pin00_coverage, slice05Parent11_pin01_coverage, slice05Parent11_pin02_coverage, slice05Parent11_pin03_coverage, slice05Parent11_pin04_coverage, slice05Parent11_pin05_coverage, slice05Parent11_pin06_coverage, slice05Parent11_pin07_coverage, slice05Parent11_pin08_coverage, slice05Parent11_pin09_coverage, slice05Parent11_pin10_coverage, Bool.true_and]

#print axioms slice05Parent11_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
