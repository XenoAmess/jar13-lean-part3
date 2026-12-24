module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent11Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent11Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent11Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent11Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent11Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent11Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent11Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent11_coverage :
    checkRegrowthRoster [slice06Parent11] Slice06Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice06Parent11 Slice06Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice06Parent11_pin00_coverage, slice06Parent11_pin01_coverage, slice06Parent11_pin02_coverage, slice06Parent11_pin03_coverage, slice06Parent11_pin04_coverage, slice06Parent11_pin05_coverage, slice06Parent11_pin06_coverage, slice06Parent11_pin07_coverage, slice06Parent11_pin08_coverage, slice06Parent11_pin09_coverage, slice06Parent11_pin10_coverage, Bool.true_and]

#print axioms slice06Parent11_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
