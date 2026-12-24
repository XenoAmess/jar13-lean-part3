module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice21Parent04Merged00

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice21Parent04_coverage :
    checkRegrowthRoster [slice21Parent04] Slice21Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice21Parent04 Slice21Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice21Parent04_pin00_coverage, slice21Parent04_pin01_coverage, slice21Parent04_pin02_coverage, slice21Parent04_pin03_coverage, slice21Parent04_pin04_coverage, slice21Parent04_pin05_coverage, slice21Parent04_pin06_coverage, slice21Parent04_pin07_coverage, slice21Parent04_pin08_coverage, slice21Parent04_pin09_coverage, slice21Parent04_pin10_coverage, Bool.true_and]

#print axioms slice21Parent04_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
