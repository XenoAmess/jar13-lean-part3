module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent18Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent18Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent18Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent18Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent18Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent18Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent18Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent18_coverage :
    checkRegrowthRoster [slice04Parent18] Slice04Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice04Parent18 Slice04Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice04Parent18_pin00_coverage, slice04Parent18_pin01_coverage, slice04Parent18_pin02_coverage, slice04Parent18_pin03_coverage, slice04Parent18_pin04_coverage, slice04Parent18_pin05_coverage, slice04Parent18_pin06_coverage, slice04Parent18_pin07_coverage, slice04Parent18_pin08_coverage, slice04Parent18_pin09_coverage, slice04Parent18_pin10_coverage, Bool.true_and]

#print axioms slice04Parent18_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
