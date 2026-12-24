module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice24Parent19Merged00

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice24Parent19_coverage :
    checkRegrowthRoster [slice24Parent19] Slice24Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice24Parent19 Slice24Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice24Parent19_pin00_coverage, slice24Parent19_pin01_coverage, slice24Parent19_pin02_coverage, slice24Parent19_pin03_coverage, slice24Parent19_pin04_coverage, slice24Parent19_pin05_coverage, slice24Parent19_pin06_coverage, slice24Parent19_pin07_coverage, slice24Parent19_pin08_coverage, slice24Parent19_pin09_coverage, slice24Parent19_pin10_coverage, Bool.true_and]

#print axioms slice24Parent19_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
