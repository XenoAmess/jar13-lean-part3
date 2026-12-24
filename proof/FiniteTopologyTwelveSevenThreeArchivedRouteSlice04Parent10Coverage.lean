module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent10Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent10Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent10Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent10Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent10Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent10Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent10Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent10_coverage :
    checkRegrowthRoster [slice04Parent10] Slice04Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice04Parent10 Slice04Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice04Parent10_pin00_coverage, slice04Parent10_pin01_coverage, slice04Parent10_pin02_coverage, slice04Parent10_pin03_coverage, slice04Parent10_pin04_coverage, slice04Parent10_pin05_coverage, slice04Parent10_pin06_coverage, slice04Parent10_pin07_coverage, slice04Parent10_pin08_coverage, slice04Parent10_pin09_coverage, slice04Parent10_pin10_coverage, Bool.true_and]

#print axioms slice04Parent10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
