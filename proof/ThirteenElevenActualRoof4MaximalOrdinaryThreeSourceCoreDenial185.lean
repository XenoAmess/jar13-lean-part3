module

public import R865MarkedCore185Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial185MaskPermissionsTreeWindow010
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 85 34 := ⟨[4, 9, 24, 25], [1, 3, 7, 8, 10, 11, 12, 14, 19, 21, 23, 27, 28, 31, 34, 51, 53, 55, 59, 62, 63, 64], #[0, 2, 0, 8, 0, 0, 0, 128, 268435712, 0, 4611686018427388928, 2048, 18446744073709555712, 0, 17179885568, 0, 0, 0, 0, 524288, 0, 270532608, 0, 17188257792, 0, 0, 0, 402653184, 268435456, 0, 0, 19327352832, 0, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 18455751272964292608, 0, 4647714815446351872, 0, 0, 0, 5188146770730811392, 0, 0, 4611686018427387904, 27670116110564327424, 18446744073709551616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 85) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 85).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 21).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 21).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness021

def originalWitnessWindow021To022 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow022To046 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 22).take 24

theorem originalWitnessesChecked022To046 :
    (originalWitnessWindow022To046).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked022To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow046To070 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 46).take 24

theorem originalWitnessesChecked046To070 :
    (originalWitnessWindow046To070).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked046To070

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow070To094 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 70).take 24

theorem originalWitnessesChecked070To094 :
    (originalWitnessWindow070To094).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked070To094

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow094To118 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 94).take 24

theorem originalWitnessesChecked094To118 :
    (originalWitnessWindow094To118).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked094To118

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow118To142 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 118).take 24

theorem originalWitnessesChecked118To142 :
    (originalWitnessWindow118To142).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked118To142

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow142To166 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 142).take 24

theorem originalWitnessesChecked142To166 :
    (originalWitnessWindow142To166).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked142To166

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow166To190 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 166).take 24

theorem originalWitnessesChecked166To190 :
    (originalWitnessWindow166To190).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked166To190

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow190To214 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 190).take 24

theorem originalWitnessesChecked190To214 :
    (originalWitnessWindow190To214).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked190To214

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow214To238 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 214).take 24

theorem originalWitnessesChecked214To238 :
    (originalWitnessWindow214To238).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked214To238

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow238To262 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 238).take 24

theorem originalWitnessesChecked238To262 :
    (originalWitnessWindow238To262).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked238To262

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow262To286 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 262).take 24

theorem originalWitnessesChecked262To286 :
    (originalWitnessWindow262To286).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked262To286

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow286To310 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 286).take 24

theorem originalWitnessesChecked286To310 :
    (originalWitnessWindow286To310).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked286To310

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow310To334 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 310).take 24

theorem originalWitnessesChecked310To334 :
    (originalWitnessWindow310To334).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked310To334

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow334To348 :
    List (BaseCocycleCoordinateWitness 13 85 34) :=
  (certificate.witnesses.toList.drop 334).take 14

theorem originalWitnessesChecked334To348 :
    (originalWitnessWindow334To348).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked334To348

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185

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
      originalWitnessWindow190To214 ++
      originalWitnessWindow214To238 ++
      originalWitnessWindow238To262 ++
      originalWitnessWindow262To286 ++
      originalWitnessWindow286To310 ++
      originalWitnessWindow310To334 ++
      originalWitnessWindow334To348 := by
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
      originalWitnessesChecked190To214,
      originalWitnessesChecked214To238,
      originalWitnessesChecked238To262,
      originalWitnessesChecked262To286,
      originalWitnessesChecked286To310,
      originalWitnessesChecked310To334,
      originalWitnessesChecked334To348, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 34
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185
