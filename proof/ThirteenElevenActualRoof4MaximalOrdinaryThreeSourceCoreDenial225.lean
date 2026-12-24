module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsTreeWindow013
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsClauseBinding
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsOriginalBitwiseWitness000Terminal
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsOriginalBitwiseWitness001Terminal
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsOriginalBitwiseWitness002Terminal
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsOriginalBitwiseWitness003Terminal
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsOriginalBitwiseWitness004Terminal
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses005To029
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses029To053
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses053To077
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses077To101
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses101To125
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses125To149
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses149To173
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses173To197
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses197To221
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses221To245
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses245To269
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses269To293
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses293To317
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses317To341
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsWitnesses341To344

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000


private theorem all_original_windows :
    certificate.witnesses.toList =
      originalWitnessWindow000To001 ++
      originalWitnessWindow001To002 ++
      originalWitnessWindow002To003 ++
      originalWitnessWindow003To004 ++
      originalWitnessWindow004To005 ++
      originalWitnessWindow005To029 ++
      originalWitnessWindow029To053 ++
      originalWitnessWindow053To077 ++
      originalWitnessWindow077To101 ++
      originalWitnessWindow101To125 ++
      originalWitnessWindow125To149 ++
      originalWitnessWindow149To173 ++
      originalWitnessWindow173To197 ++
      originalWitnessWindow197To221 ++
      originalWitnessWindow221To245 ++
      originalWitnessWindow245To269 ++
      originalWitnessWindow269To293 ++
      originalWitnessWindow293To317 ++
      originalWitnessWindow317To341 ++
      originalWitnessWindow341To344 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To001,
      originalWitnessesChecked001To002,
      originalWitnessesChecked002To003,
      originalWitnessesChecked003To004,
      originalWitnessesChecked004To005,
      originalWitnessesChecked005To029,
      originalWitnessesChecked029To053,
      originalWitnessesChecked053To077,
      originalWitnessesChecked077To101,
      originalWitnessesChecked101To125,
      originalWitnessesChecked125To149,
      originalWitnessesChecked149To173,
      originalWitnessesChecked173To197,
      originalWitnessesChecked197To221,
      originalWitnessesChecked221To245,
      originalWitnessesChecked245To269,
      originalWitnessesChecked269To293,
      originalWitnessesChecked293To317,
      originalWitnessesChecked317To341,
      originalWitnessesChecked341To344, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 26
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225
