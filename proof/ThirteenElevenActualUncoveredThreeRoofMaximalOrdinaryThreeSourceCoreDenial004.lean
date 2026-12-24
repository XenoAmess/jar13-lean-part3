module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsCoordinateTables
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses072To096
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses168To192
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses264To288
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses360To384
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses456To480
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses552To576
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses648To672
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses744To768
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses840To864
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial004MaskPermissionsWitnesses936To960
public import R865ThreeCore004Part024
public import R865ThreeCore004Part025
public import R865ThreeCore004Part026

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualUncoveredThreeRoofMaximalOrdinaryThreeSourceCoreDenial004

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000


private theorem all_original_windows :
    certificate.witnesses.toList =
      originalWitnessWindow000To024 ++
      originalWitnessWindow024To048 ++
      originalWitnessWindow048To072 ++
      originalWitnessWindow072To096 ++
      originalWitnessWindow096To120 ++
      originalWitnessWindow120To144 ++
      originalWitnessWindow144To168 ++
      originalWitnessWindow168To192 ++
      originalWitnessWindow192To216 ++
      originalWitnessWindow216To240 ++
      originalWitnessWindow240To264 ++
      originalWitnessWindow264To288 ++
      originalWitnessWindow288To312 ++
      originalWitnessWindow312To336 ++
      originalWitnessWindow336To360 ++
      originalWitnessWindow360To384 ++
      originalWitnessWindow384To408 ++
      originalWitnessWindow408To432 ++
      originalWitnessWindow432To456 ++
      originalWitnessWindow456To480 ++
      originalWitnessWindow480To504 ++
      originalWitnessWindow504To528 ++
      originalWitnessWindow528To552 ++
      originalWitnessWindow552To576 ++
      originalWitnessWindow576To600 ++
      originalWitnessWindow600To624 ++
      originalWitnessWindow624To648 ++
      originalWitnessWindow648To672 ++
      originalWitnessWindow672To696 ++
      originalWitnessWindow696To720 ++
      originalWitnessWindow720To744 ++
      originalWitnessWindow744To768 ++
      originalWitnessWindow768To792 ++
      originalWitnessWindow792To816 ++
      originalWitnessWindow816To840 ++
      originalWitnessWindow840To864 ++
      originalWitnessWindow864To888 ++
      originalWitnessWindow888To912 ++
      originalWitnessWindow912To936 ++
      originalWitnessWindow936To960 ++
      originalWitnessWindow960To984 ++
      originalWitnessWindow984To1008 ++
      originalWitnessWindow1008To1032 ++
      originalWitnessWindow1032To1056 ++
      originalWitnessWindow1056To1080 ++
      originalWitnessWindow1080To1104 ++
      originalWitnessWindow1104To1128 ++
      originalWitnessWindow1128To1152 ++
      originalWitnessWindow1152To1176 ++
      originalWitnessWindow1176To1193 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To024,
      originalWitnessesChecked024To048,
      originalWitnessesChecked048To072,
      originalWitnessesChecked072To096,
      originalWitnessesChecked096To120,
      originalWitnessesChecked120To144,
      originalWitnessesChecked144To168,
      originalWitnessesChecked168To192,
      originalWitnessesChecked192To216,
      originalWitnessesChecked216To240,
      originalWitnessesChecked240To264,
      originalWitnessesChecked264To288,
      originalWitnessesChecked288To312,
      originalWitnessesChecked312To336,
      originalWitnessesChecked336To360,
      originalWitnessesChecked360To384,
      originalWitnessesChecked384To408,
      originalWitnessesChecked408To432,
      originalWitnessesChecked432To456,
      originalWitnessesChecked456To480,
      originalWitnessesChecked480To504,
      originalWitnessesChecked504To528,
      originalWitnessesChecked528To552,
      originalWitnessesChecked552To576,
      originalWitnessesChecked576To600,
      originalWitnessesChecked600To624,
      originalWitnessesChecked624To648,
      originalWitnessesChecked648To672,
      originalWitnessesChecked672To696,
      originalWitnessesChecked696To720,
      originalWitnessesChecked720To744,
      originalWitnessesChecked744To768,
      originalWitnessesChecked768To792,
      originalWitnessesChecked792To816,
      originalWitnessesChecked816To840,
      originalWitnessesChecked840To864,
      originalWitnessesChecked864To888,
      originalWitnessesChecked888To912,
      originalWitnessesChecked912To936,
      originalWitnessesChecked936To960,
      originalWitnessesChecked960To984,
      originalWitnessesChecked984To1008,
      originalWitnessesChecked1008To1032,
      originalWitnessesChecked1032To1056,
      originalWitnessesChecked1056To1080,
      originalWitnessesChecked1080To1104,
      originalWitnessesChecked1104To1128,
      originalWitnessesChecked1128To1152,
      originalWitnessesChecked1152To1176,
      originalWitnessesChecked1176To1193, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 39
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualUncoveredThreeRoofMaximalOrdinaryThreeSourceCoreDenial004
