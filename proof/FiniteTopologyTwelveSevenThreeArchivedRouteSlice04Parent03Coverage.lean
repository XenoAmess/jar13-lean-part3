module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent03Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent03Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent03Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent03Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent03Pins040506070809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent03Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent03_coverage :
    checkRegrowthRoster [slice04Parent03] Slice04Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice04Parent03 Slice04Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice04Parent03_pin00_coverage, slice04Parent03_pin01_coverage, slice04Parent03_pin02_coverage, slice04Parent03_pin03_coverage, slice04Parent03_pin04_coverage, slice04Parent03_pin05_coverage, slice04Parent03_pin06_coverage, slice04Parent03_pin07_coverage, slice04Parent03_pin08_coverage, slice04Parent03_pin09_coverage, slice04Parent03_pin10_coverage, Bool.true_and]

#print axioms slice04Parent03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
