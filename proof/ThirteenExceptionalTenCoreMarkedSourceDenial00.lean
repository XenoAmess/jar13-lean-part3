module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial00TreeWindow024
public import FiniteTopologyR865ExceptionalTenDenial00ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses000To001
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses001To002
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses002To003
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses003To004
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses004To005
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses005To006
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses006To007
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses007To008
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses008To009
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses009To010
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses010To011
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses011To012
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses012To013
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses013To014
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses014To015
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses015To016
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses016To017
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses017To025
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses025To049
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses049To073
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses073To097
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses097To121
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses121To145
public import FiniteTopologyR865ExceptionalTenDenial00OriginalWitnesses145To172

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial00

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 80000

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
      originalWitnessWindow017To025 ++
      originalWitnessWindow025To049 ++
      originalWitnessWindow049To073 ++
      originalWitnessWindow073To097 ++
      originalWitnessWindow097To121 ++
      originalWitnessWindow121To145 ++
      originalWitnessWindow145To172 := by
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
      originalWitnessesChecked017To025,
      originalWitnessesChecked025To049,
      originalWitnessesChecked049To073,
      originalWitnessesChecked073To097,
      originalWitnessesChecked097To121,
      originalWitnessesChecked121To145,
      originalWitnessesChecked145To172,
    Bool.and_self]

/-- No categorical first-subdivision two-cover for the original marked source row. -/
theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 25
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial00
