module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice21Parent06Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice21Parent06_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent06 9).all (fun inserted =>
      (parentRouteKeys slice21Parent06 Slice21Routes).contains
        (candidateKey slice21Parent06 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent06 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent06_pin09_coverage

theorem slice21Parent06_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent06 10).all (fun inserted =>
      (parentRouteKeys slice21Parent06 Slice21Routes).contains
        (candidateKey slice21Parent06 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent06 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent06_pin10_coverage

theorem slice21Parent06_coverage :
    checkRegrowthRoster [slice21Parent06] Slice21Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice21Parent06 Slice21Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice21Parent06_pin00_coverage, slice21Parent06_pin01_coverage, slice21Parent06_pin02_coverage, slice21Parent06_pin03_coverage, slice21Parent06_pin04_coverage, slice21Parent06_pin05_coverage, slice21Parent06_pin06_coverage, slice21Parent06_pin07_coverage, slice21Parent06_pin08_coverage, slice21Parent06_pin09_coverage, slice21Parent06_pin10_coverage, Bool.true_and]

#print axioms slice21Parent06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
