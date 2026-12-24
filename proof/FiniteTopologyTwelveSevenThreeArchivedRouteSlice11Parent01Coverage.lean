module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent01Pins0001
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent01Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent01Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent01Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent01Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent01Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent01Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent01_coverage :
    checkRegrowthRoster [slice11Parent01] Slice11Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice11Parent01 Slice11Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice11Parent01_pin00_coverage, slice11Parent01_pin01_coverage, slice11Parent01_pin02_coverage, slice11Parent01_pin03_coverage, slice11Parent01_pin04_coverage, slice11Parent01_pin05_coverage, slice11Parent01_pin06_coverage, slice11Parent01_pin07_coverage, slice11Parent01_pin08_coverage, slice11Parent01_pin09_coverage, slice11Parent01_pin10_coverage, Bool.true_and]

#print axioms slice11Parent01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
