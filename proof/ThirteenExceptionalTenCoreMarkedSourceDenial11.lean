module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial11TreeWindow024
public import FiniteTopologyR865ExceptionalTenDenial11ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses000To001
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses001To002
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses002To003
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses003To004
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses004To005
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses005To006
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses006To007
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses007To008
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses008To009
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses009To010
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses010To011
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses011To012
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses012To013
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses013To014
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses014To015
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses015To016
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses016To017
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses017To018
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses018To042
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses042To066
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses066To090
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses090To114
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses114To138
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses138To162
public import FiniteTopologyR865ExceptionalTenDenial11Witnesses162To182

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial11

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
      originalWitnessWindow017To018 ++
      originalWitnessWindow018To042 ++
      originalWitnessWindow042To066 ++
      originalWitnessWindow066To090 ++
      originalWitnessWindow090To114 ++
      originalWitnessWindow114To138 ++
      originalWitnessWindow138To162 ++
      originalWitnessWindow162To182 := by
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
      originalWitnessesChecked017To018,
      originalWitnessesChecked018To042,
      originalWitnessesChecked042To066,
      originalWitnessesChecked066To090,
      originalWitnessesChecked090To114,
      originalWitnessesChecked114To138,
      originalWitnessesChecked138To162,
      originalWitnessesChecked162To182, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 28
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial11
