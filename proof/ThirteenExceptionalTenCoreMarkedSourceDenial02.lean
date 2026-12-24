module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial02TreeWindow030
public import FiniteTopologyR865ExceptionalTenDenial02ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses000To001
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses001To002
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses002To003
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses003To004
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses004To005
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses005To006
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses006To007
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses007To008
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses008To009
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses009To010
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses010To011
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses011To012
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses012To013
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses013To014
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses014To015
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses015To016
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses016To017
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses017To018
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses018To019
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses019To043
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses043To067
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses067To091
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses091To115
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses115To139
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses139To163
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses163To187
public import FiniteTopologyR865ExceptionalTenDenial02Witnesses187To191

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial02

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
      originalWitnessWindow018To019 ++
      originalWitnessWindow019To043 ++
      originalWitnessWindow043To067 ++
      originalWitnessWindow067To091 ++
      originalWitnessWindow091To115 ++
      originalWitnessWindow115To139 ++
      originalWitnessWindow139To163 ++
      originalWitnessWindow163To187 ++
      originalWitnessWindow187To191 := by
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
      originalWitnessesChecked018To019,
      originalWitnessesChecked019To043,
      originalWitnessesChecked043To067,
      originalWitnessesChecked067To091,
      originalWitnessesChecked091To115,
      originalWitnessesChecked115To139,
      originalWitnessesChecked139To163,
      originalWitnessesChecked163To187,
      originalWitnessesChecked187To191, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 29
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial02
