module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent03Pins0001
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent03Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent03Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent03Pins040506070809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent03Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent03_coverage :
    checkRegrowthRoster [slice03Parent03] Slice03Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice03Parent03 Slice03Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice03Parent03_pin00_coverage, slice03Parent03_pin01_coverage, slice03Parent03_pin02_coverage, slice03Parent03_pin03_coverage, slice03Parent03_pin04_coverage, slice03Parent03_pin05_coverage, slice03Parent03_pin06_coverage, slice03Parent03_pin07_coverage, slice03Parent03_pin08_coverage, slice03Parent03_pin09_coverage, slice03Parent03_pin10_coverage, Bool.true_and]

#print axioms slice03Parent03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
