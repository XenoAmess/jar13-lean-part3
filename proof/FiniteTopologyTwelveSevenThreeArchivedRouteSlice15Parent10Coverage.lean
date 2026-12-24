module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent10Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent10_coverage :
    checkRegrowthRoster [slice15Parent10] Slice15Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice15Parent10 Slice15Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice15Parent10_pin00_coverage, slice15Parent10_pin01_coverage, slice15Parent10_pin02_coverage, slice15Parent10_pin03_coverage, slice15Parent10_pin04_coverage, slice15Parent10_pin05_coverage, slice15Parent10_pin06_coverage, slice15Parent10_pin07_coverage, slice15Parent10_pin08_coverage, slice15Parent10_pin09_coverage, slice15Parent10_pin10_coverage, Bool.true_and]

#print axioms slice15Parent10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
