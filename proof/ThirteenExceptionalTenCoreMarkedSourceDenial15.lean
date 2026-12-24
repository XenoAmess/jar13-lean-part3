module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial15TreeWindow022
public import FiniteTopologyR865ExceptionalTenDenial15ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses000To001
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses001To002
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses002To003
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses003To004
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses004To005
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses005To006
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses006To007
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses007To008
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses008To009
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses009To010
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses010To011
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses011To012
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses012To013
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses013To014
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses014To015
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses015To016
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses016To017
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses017To041
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses041To065
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses065To089
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses089To113
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses113To137
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses137To161
public import FiniteTopologyR865ExceptionalTenDenial15Witnesses161To171

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial15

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
      originalWitnessWindow013To014 ++
      originalWitnessWindow014To015 ++
      originalWitnessWindow015To016 ++
      originalWitnessWindow016To017 ++
      originalWitnessWindow017To041 ++
      originalWitnessWindow041To065 ++
      originalWitnessWindow065To089 ++
      originalWitnessWindow089To113 ++
      originalWitnessWindow113To137 ++
      originalWitnessWindow137To161 ++
      originalWitnessWindow161To171 := by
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
      originalWitnessesChecked013To014,
      originalWitnessesChecked014To015,
      originalWitnessesChecked015To016,
      originalWitnessesChecked016To017,
      originalWitnessesChecked017To041,
      originalWitnessesChecked041To065,
      originalWitnessesChecked065To089,
      originalWitnessesChecked089To113,
      originalWitnessesChecked113To137,
      originalWitnessesChecked137To161,
      originalWitnessesChecked161To171, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 24
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial15
