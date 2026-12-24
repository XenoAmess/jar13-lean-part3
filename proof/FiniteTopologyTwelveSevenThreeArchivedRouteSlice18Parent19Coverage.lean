module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent19Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent19_coverage :
    checkRegrowthRoster [slice18Parent19] Slice18Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice18Parent19 Slice18Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice18Parent19_pin00_coverage, slice18Parent19_pin01_coverage, slice18Parent19_pin02_coverage, slice18Parent19_pin03_coverage, slice18Parent19_pin04_coverage, slice18Parent19_pin05_coverage, slice18Parent19_pin06_coverage, slice18Parent19_pin07_coverage, slice18Parent19_pin08_coverage, slice18Parent19_pin09_coverage, slice18Parent19_pin10_coverage, Bool.true_and]

#print axioms slice18Parent19_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
