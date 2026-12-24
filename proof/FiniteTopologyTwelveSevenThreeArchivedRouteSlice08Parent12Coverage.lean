module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent12Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent12Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent12Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent12Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent12Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent12Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent12Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent12_coverage :
    checkRegrowthRoster [slice08Parent12] Slice08Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice08Parent12 Slice08Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice08Parent12_pin00_coverage, slice08Parent12_pin01_coverage, slice08Parent12_pin02_coverage, slice08Parent12_pin03_coverage, slice08Parent12_pin04_coverage, slice08Parent12_pin05_coverage, slice08Parent12_pin06_coverage, slice08Parent12_pin07_coverage, slice08Parent12_pin08_coverage, slice08Parent12_pin09_coverage, slice08Parent12_pin10_coverage, Bool.true_and]

#print axioms slice08Parent12_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
