module

public import R865MarkedCore107Part002
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial107MaskPermissionsClauses
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 67 28 := ⟨[14, 15, 18, 19, 21, 26], [1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 29, 32, 33, 34, 39, 42, 43, 44, 46, 47, 48, 49, 52, 53, 54, 56, 59, 60, 63, 64], #[0, 558991711561334287, 4, 8, 16, 0, 0, 4503599627370624, 9007199254741248, 512, 0, 558446353793957376, 4398046515200, 8796093030400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 4402341478400, 8804682956800, 18446744606285496320, 0, 0, 0, 0, 549755813888, 0, 0, 4398046511104, 8796093022208, 17592186044416, 0, 558991711561318400, 4644337115725824, 9288674231451648, 562949953421312, 0, 0, 4503599627370496, 9007199254740992, 558446353793941504, 0, 558446353793941504, 0, 0, 29399498916693541375, 19599666110892343792, 0, 0, 27670116659783270400, 18446744606285496320, 0, 0]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 67) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 67).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness006
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006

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
    ((certificate.witnesses.toList.drop 6).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 6).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness006

def originalWitnessWindow006To007 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 6).take 1

theorem originalWitnessesChecked006To007 :
    (originalWitnessWindow006To007).all originalWitnessChecker = true :=
  OriginalBitwiseWitness006.archivedCoordinatePassed

#print axioms originalWitnessesChecked006To007

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow007To031 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 7).take 24

theorem originalWitnessesChecked007To031 :
    (originalWitnessWindow007To031).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked007To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow031To055 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 31).take 24

theorem originalWitnessesChecked031To055 :
    (originalWitnessWindow031To055).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked031To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow055To079 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 55).take 24

theorem originalWitnessesChecked055To079 :
    (originalWitnessWindow055To079).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked055To079

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow079To103 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 79).take 24

theorem originalWitnessesChecked079To103 :
    (originalWitnessWindow079To103).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked079To103

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow103To127 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 103).take 24

theorem originalWitnessesChecked103To127 :
    (originalWitnessWindow103To127).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked103To127

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow127To151 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 127).take 24

theorem originalWitnessesChecked127To151 :
    (originalWitnessWindow127To151).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked127To151

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow151To175 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 151).take 24

theorem originalWitnessesChecked151To175 :
    (originalWitnessWindow151To175).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked151To175

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow175To199 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 175).take 24

theorem originalWitnessesChecked175To199 :
    (originalWitnessWindow175To199).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked175To199

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow199To223 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 199).take 24

theorem originalWitnessesChecked199To223 :
    (originalWitnessWindow199To223).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked199To223

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow223To247 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 223).take 24

theorem originalWitnessesChecked223To247 :
    (originalWitnessWindow223To247).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked223To247

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow247To271 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 247).take 24

theorem originalWitnessesChecked247To271 :
    (originalWitnessWindow247To271).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked247To271

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow271To295 :
    List (BaseCocycleCoordinateWitness 11 67 28) :=
  (certificate.witnesses.toList.drop 271).take 24

theorem originalWitnessesChecked271To295 :
    (originalWitnessWindow271To295).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked271To295

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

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
      originalWitnessWindow007To031 ++
      originalWitnessWindow031To055 ++
      originalWitnessWindow055To079 ++
      originalWitnessWindow079To103 ++
      originalWitnessWindow103To127 ++
      originalWitnessWindow127To151 ++
      originalWitnessWindow151To175 ++
      originalWitnessWindow175To199 ++
      originalWitnessWindow199To223 ++
      originalWitnessWindow223To247 ++
      originalWitnessWindow247To271 ++
      originalWitnessWindow271To295 := by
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
      originalWitnessesChecked007To031,
      originalWitnessesChecked031To055,
      originalWitnessesChecked055To079,
      originalWitnessesChecked079To103,
      originalWitnessesChecked103To127,
      originalWitnessesChecked127To151,
      originalWitnessesChecked151To175,
      originalWitnessesChecked175To199,
      originalWitnessesChecked199To223,
      originalWitnessesChecked223To247,
      originalWitnessesChecked247To271,
      originalWitnessesChecked271To295, Bool.and_self]

theorem denies (ord : StrictOrder 11 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 28
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107
