module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice17Parent04_coverage :
    checkRegrowthRoster [slice17Parent04] Slice17Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice17Parent04 Slice17Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice17Parent04_pin00_coverage, slice17Parent04_pin01_coverage, slice17Parent04_pin02_coverage, slice17Parent04_pin03_coverage, slice17Parent04_pin04_coverage, slice17Parent04_pin05_coverage, slice17Parent04_pin06_coverage, slice17Parent04_pin07_coverage, slice17Parent04_pin08_coverage, slice17Parent04_pin09_coverage, slice17Parent04_pin10_coverage, Bool.true_and]

#print axioms slice17Parent04_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
