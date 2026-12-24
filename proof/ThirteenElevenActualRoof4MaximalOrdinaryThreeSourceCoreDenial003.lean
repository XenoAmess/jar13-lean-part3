module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial003MaskPermissionsWitnesses362To364

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial003

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000


private theorem all_original_windows :
    certificate.witnesses.toList =
      originalWitnessWindow000To001 ++
      originalWitnessWindow001To002 ++
      originalWitnessWindow002To026 ++
      originalWitnessWindow026To050 ++
      originalWitnessWindow050To074 ++
      originalWitnessWindow074To098 ++
      originalWitnessWindow098To122 ++
      originalWitnessWindow122To146 ++
      originalWitnessWindow146To170 ++
      originalWitnessWindow170To194 ++
      originalWitnessWindow194To218 ++
      originalWitnessWindow218To242 ++
      originalWitnessWindow242To266 ++
      originalWitnessWindow266To290 ++
      originalWitnessWindow290To314 ++
      originalWitnessWindow314To338 ++
      originalWitnessWindow338To362 ++
      originalWitnessWindow362To364 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To001,
      originalWitnessesChecked001To002,
      originalWitnessesChecked002To026,
      originalWitnessesChecked026To050,
      originalWitnessesChecked050To074,
      originalWitnessesChecked074To098,
      originalWitnessesChecked098To122,
      originalWitnessesChecked122To146,
      originalWitnessesChecked146To170,
      originalWitnessesChecked170To194,
      originalWitnessesChecked194To218,
      originalWitnessesChecked218To242,
      originalWitnessesChecked242To266,
      originalWitnessesChecked266To290,
      originalWitnessesChecked290To314,
      originalWitnessesChecked314To338,
      originalWitnessesChecked338To362,
      originalWitnessesChecked362To364, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 29
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial003
