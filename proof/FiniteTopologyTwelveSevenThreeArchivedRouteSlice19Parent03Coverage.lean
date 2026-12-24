module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice19Parent03Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice19Parent03_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 6).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin06_coverage

theorem slice19Parent03_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 7).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin07_coverage

theorem slice19Parent03_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 8).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin08_coverage

theorem slice19Parent03_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 9).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin09_coverage

theorem slice19Parent03_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 10).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin10_coverage

theorem slice19Parent03_coverage :
    checkRegrowthRoster [slice19Parent03] Slice19Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice19Parent03 Slice19Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice19Parent03_pin00_coverage, slice19Parent03_pin01_coverage, slice19Parent03_pin02_coverage, slice19Parent03_pin03_coverage, slice19Parent03_pin04_coverage, slice19Parent03_pin05_coverage, slice19Parent03_pin06_coverage, slice19Parent03_pin07_coverage, slice19Parent03_pin08_coverage, slice19Parent03_pin09_coverage, slice19Parent03_pin10_coverage, Bool.true_and]

#print axioms slice19Parent03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
