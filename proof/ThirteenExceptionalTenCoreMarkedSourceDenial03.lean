module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial03TreeWindow023
public import FiniteTopologyR865ExceptionalTenDenial03ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses000To001
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses001To002
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses002To003
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses003To004
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses004To005
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses005To006
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses006To007
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses007To008
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses008To009
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses009To010
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses010To011
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses011To012
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses012To013
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses013To014
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses014To015
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses015To016
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses016To017
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses017To018
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses018To019
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses019To020
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses020To044
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses044To068
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses068To092
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses092To116
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses116To140
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses140To164
public import FiniteTopologyR865ExceptionalTenDenial03Witnesses164To167

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial03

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
      originalWitnessWindow019To020 ++
      originalWitnessWindow020To044 ++
      originalWitnessWindow044To068 ++
      originalWitnessWindow068To092 ++
      originalWitnessWindow092To116 ++
      originalWitnessWindow116To140 ++
      originalWitnessWindow140To164 ++
      originalWitnessWindow164To167 := by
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
      originalWitnessesChecked019To020,
      originalWitnessesChecked020To044,
      originalWitnessesChecked044To068,
      originalWitnessesChecked068To092,
      originalWitnessesChecked092To116,
      originalWitnessesChecked116To140,
      originalWitnessesChecked140To164,
      originalWitnessesChecked164To167, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 25
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial03
