module

public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ExceptionalTenDenial04TreeWindow036
public import FiniteTopologyR865ExceptionalTenDenial04ClauseBinding
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses000To001
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses001To002
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses002To003
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses003To004
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses004To005
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses005To006
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses006To007
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses007To008
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses008To009
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses009To010
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses010To011
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses011To012
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses012To013
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses013To014
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses014To015
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses015To016
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses016To017
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses017To018
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses018To019
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses019To020
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses020To021
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses021To022
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses022To023
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses023To024
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses024To048
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses048To072
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses072To096
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses096To120
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses120To144
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses144To168
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses168To192
public import FiniteTopologyR865ExceptionalTenDenial04Witnesses192To199

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial04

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
      originalWitnessWindow022To023 ++
      originalWitnessWindow023To024 ++
      originalWitnessWindow024To048 ++
      originalWitnessWindow048To072 ++
      originalWitnessWindow072To096 ++
      originalWitnessWindow096To120 ++
      originalWitnessWindow120To144 ++
      originalWitnessWindow144To168 ++
      originalWitnessWindow168To192 ++
      originalWitnessWindow192To199 := by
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
      originalWitnessesChecked022To023,
      originalWitnessesChecked023To024,
      originalWitnessesChecked024To048,
      originalWitnessesChecked048To072,
      originalWitnessesChecked072To096,
      originalWitnessesChecked096To120,
      originalWitnessesChecked120To144,
      originalWitnessesChecked144To168,
      originalWitnessesChecked168To192,
      originalWitnessesChecked192To199, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 31
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ originalTreeForces000000
    exact forced

#print axioms denies

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial04
