module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent01Pins0001
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent01Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent01Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent01Pins040506070809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent01Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent01_coverage :
    checkRegrowthRoster [slice03Parent01] Slice03Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice03Parent01 Slice03Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice03Parent01_pin00_coverage, slice03Parent01_pin01_coverage, slice03Parent01_pin02_coverage, slice03Parent01_pin03_coverage, slice03Parent01_pin04_coverage, slice03Parent01_pin05_coverage, slice03Parent01_pin06_coverage, slice03Parent01_pin07_coverage, slice03Parent01_pin08_coverage, slice03Parent01_pin09_coverage, slice03Parent01_pin10_coverage, Bool.true_and]

#print axioms slice03Parent01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
