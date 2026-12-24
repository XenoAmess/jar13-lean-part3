module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial07TreeWindow028
public import FiniteTopologyR865ExceptionalTenDenial07ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses000To001
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses001To002
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses002To003
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses003To004
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses004To005
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses005To006
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses006To007
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses007To008
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses008To009
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses009To010
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses010To011
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses011To012
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses012To013
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses013To014
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses014To015
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses015To016
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses016To017
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses017To018
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses018To019
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses019To020
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses020To021
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses021To022
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses022To046
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses046To070
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses070To094
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses094To118
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses118To142
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses142To166
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses166To190
public import FiniteTopologyR865ExceptionalTenDenial07Witnesses190To213

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial07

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
      originalWitnessWindow020To021 ++
      originalWitnessWindow021To022 ++
      originalWitnessWindow022To046 ++
      originalWitnessWindow046To070 ++
      originalWitnessWindow070To094 ++
      originalWitnessWindow094To118 ++
      originalWitnessWindow118To142 ++
      originalWitnessWindow142To166 ++
      originalWitnessWindow166To190 ++
      originalWitnessWindow190To213 := by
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
      originalWitnessesChecked020To021,
      originalWitnessesChecked021To022,
      originalWitnessesChecked022To046,
      originalWitnessesChecked046To070,
      originalWitnessesChecked070To094,
      originalWitnessesChecked094To118,
      originalWitnessesChecked118To142,
      originalWitnessesChecked142To166,
      originalWitnessesChecked166To190,
      originalWitnessesChecked190To213, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 25
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial07
