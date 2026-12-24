module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial24TreeWindow026
public import FiniteTopologyR865ExceptionalTenDenial24ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses000To001
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses001To002
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses002To003
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses003To004
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses004To005
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses005To006
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses006To007
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses007To008
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses008To009
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses009To010
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses010To011
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses011To012
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses012To013
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses013To037
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses037To061
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses061To085
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses085To109
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses109To133
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses133To157
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses157To181
public import FiniteTopologyR865ExceptionalTenDenial24Witnesses181To185

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial24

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
      originalWitnessWindow005To006 ++
      originalWitnessWindow006To007 ++
      originalWitnessWindow007To008 ++
      originalWitnessWindow008To009 ++
      originalWitnessWindow009To010 ++
      originalWitnessWindow010To011 ++
      originalWitnessWindow011To012 ++
      originalWitnessWindow012To013 ++
      originalWitnessWindow013To037 ++
      originalWitnessWindow037To061 ++
      originalWitnessWindow061To085 ++
      originalWitnessWindow085To109 ++
      originalWitnessWindow109To133 ++
      originalWitnessWindow133To157 ++
      originalWitnessWindow157To181 ++
      originalWitnessWindow181To185 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To001,
      originalWitnessesChecked001To002,
      originalWitnessesChecked002To003,
      originalWitnessesChecked003To004,
      originalWitnessesChecked004To005,
      originalWitnessesChecked005To006,
      originalWitnessesChecked006To007,
      originalWitnessesChecked007To008,
      originalWitnessesChecked008To009,
      originalWitnessesChecked009To010,
      originalWitnessesChecked010To011,
      originalWitnessesChecked011To012,
      originalWitnessesChecked012To013,
      originalWitnessesChecked013To037,
      originalWitnessesChecked037To061,
      originalWitnessesChecked061To085,
      originalWitnessesChecked085To109,
      originalWitnessesChecked109To133,
      originalWitnessesChecked133To157,
      originalWitnessesChecked157To181,
      originalWitnessesChecked181To185, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 25
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial24
