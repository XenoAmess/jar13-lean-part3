module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial08TreeWindow029
public import FiniteTopologyR865ExceptionalTenDenial08ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink000
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink001
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink002
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink003
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink004
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink005
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink006
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink007
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink008
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink009
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink010
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink011
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink012
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink013
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink014
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink015
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink016
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink017
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink018
public import FiniteTopologyR865ExceptionalTenDenial08OriginalWitnessProofLink019
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses020To044
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses044To068
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses068To092
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses092To116
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses116To140
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses140To164
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses164To188
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses188To212
public import FiniteTopologyR865ExceptionalTenDenial08Witnesses212To233

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08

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
      originalWitnessWindow164To188 ++
      originalWitnessWindow188To212 ++
      originalWitnessWindow212To233 := by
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
      originalWitnessesChecked164To188,
      originalWitnessesChecked188To212,
      originalWitnessesChecked212To233, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 33
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08
