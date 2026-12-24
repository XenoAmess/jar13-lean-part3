module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice22Parent05Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice22Parent05_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent05 10).all (fun inserted =>
      (parentRouteKeys slice22Parent05 Slice22Routes).contains
        (candidateKey slice22Parent05 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent05 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent05_pin10_coverage

theorem slice22Parent05_coverage :
    checkRegrowthRoster [slice22Parent05] Slice22Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice22Parent05 Slice22Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice22Parent05_pin00_coverage, slice22Parent05_pin01_coverage, slice22Parent05_pin02_coverage, slice22Parent05_pin03_coverage, slice22Parent05_pin04_coverage, slice22Parent05_pin05_coverage, slice22Parent05_pin06_coverage, slice22Parent05_pin07_coverage, slice22Parent05_pin08_coverage, slice22Parent05_pin09_coverage, slice22Parent05_pin10_coverage, Bool.true_and]

#print axioms slice22Parent05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
