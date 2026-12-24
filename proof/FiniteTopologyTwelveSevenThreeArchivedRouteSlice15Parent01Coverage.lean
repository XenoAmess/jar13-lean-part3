module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent01Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent01_coverage :
    checkRegrowthRoster [slice15Parent01] Slice15Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice15Parent01 Slice15Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice15Parent01_pin00_coverage, slice15Parent01_pin01_coverage, slice15Parent01_pin02_coverage, slice15Parent01_pin03_coverage, slice15Parent01_pin04_coverage, slice15Parent01_pin05_coverage, slice15Parent01_pin06_coverage, slice15Parent01_pin07_coverage, slice15Parent01_pin08_coverage, slice15Parent01_pin09_coverage, slice15Parent01_pin10_coverage, Bool.true_and]

#print axioms slice15Parent01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
