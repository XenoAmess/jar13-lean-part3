module

public import R865MarkedCore027Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial027MaskPermissionsTreeWindow008
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 77 31 := ⟨[12, 13, 15, 20, 22, 28], [3, 4, 5, 6, 7, 8, 10, 11, 33, 37, 38, 39, 40, 41, 42, 44, 46, 50, 51, 52, 54, 55, 57, 65, 69, 70, 73], #[0, 0, 0, 8, 16, 32, 1099511627840, 128, 256, 0, 1024, 9445021231304109197312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 137438953472, 2473901162496, 549755813888, 1099511627776, 2199023255552, 21990232555520, 0, 17592186044416, 0, 70368744177664, 0, 0, 0, 145241087982698496, 20266198323167232, 22517998136852480, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 11252840506175307909392, 0, 0, 0, 10035319293737539995664, 10625648885217122846976, 0, 0, 9445021231304109197312, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 77) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 77).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness003
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003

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
    ((certificate.witnesses.toList.drop 3).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 3).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness003

def originalWitnessWindow003To004 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 3).take 1

theorem originalWitnessesChecked003To004 :
    (originalWitnessWindow003To004).all originalWitnessChecker = true :=
  OriginalBitwiseWitness003.archivedCoordinatePassed

#print axioms originalWitnessesChecked003To004

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow004To028 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 4).take 24

theorem originalWitnessesChecked004To028 :
    (originalWitnessWindow004To028).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked004To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow028To052 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 28).take 24

theorem originalWitnessesChecked028To052 :
    (originalWitnessWindow028To052).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked028To052

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow052To076 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 52).take 24

theorem originalWitnessesChecked052To076 :
    (originalWitnessWindow052To076).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked052To076

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow076To100 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 76).take 24

theorem originalWitnessesChecked076To100 :
    (originalWitnessWindow076To100).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked076To100

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow100To124 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 100).take 24

theorem originalWitnessesChecked100To124 :
    (originalWitnessWindow100To124).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked100To124

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow124To148 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 124).take 24

theorem originalWitnessesChecked124To148 :
    (originalWitnessWindow124To148).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked124To148

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow148To172 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 148).take 24

theorem originalWitnessesChecked148To172 :
    (originalWitnessWindow148To172).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked148To172

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow172To196 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 172).take 24

theorem originalWitnessesChecked172To196 :
    (originalWitnessWindow172To196).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked172To196

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow196To220 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 196).take 24

theorem originalWitnessesChecked196To220 :
    (originalWitnessWindow196To220).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked196To220

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow220To244 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 220).take 24

theorem originalWitnessesChecked220To244 :
    (originalWitnessWindow220To244).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked220To244

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow244To268 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 244).take 24

theorem originalWitnessesChecked244To268 :
    (originalWitnessWindow244To268).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked244To268

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow268To292 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 268).take 24

theorem originalWitnessesChecked268To292 :
    (originalWitnessWindow268To292).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked268To292

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow292To316 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 292).take 24

theorem originalWitnessesChecked292To316 :
    (originalWitnessWindow292To316).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked292To316

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow316To340 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 316).take 24

theorem originalWitnessesChecked316To340 :
    (originalWitnessWindow316To340).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked316To340

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow340To364 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 340).take 24

theorem originalWitnessesChecked340To364 :
    (originalWitnessWindow340To364).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked340To364

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow364To388 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 364).take 24

theorem originalWitnessesChecked364To388 :
    (originalWitnessWindow364To388).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked364To388

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow388To412 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 388).take 24

theorem originalWitnessesChecked388To412 :
    (originalWitnessWindow388To412).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked388To412

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow412To426 :
    List (BaseCocycleCoordinateWitness 13 77 31) :=
  (certificate.witnesses.toList.drop 412).take 14

theorem originalWitnessesChecked412To426 :
    (originalWitnessWindow412To426).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked412To426

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000


private theorem all_original_windows :
    certificate.witnesses.toList =
      originalWitnessWindow000To001 ++
      originalWitnessWindow001To002 ++
      originalWitnessWindow002To003 ++
      originalWitnessWindow003To004 ++
      originalWitnessWindow004To028 ++
      originalWitnessWindow028To052 ++
      originalWitnessWindow052To076 ++
      originalWitnessWindow076To100 ++
      originalWitnessWindow100To124 ++
      originalWitnessWindow124To148 ++
      originalWitnessWindow148To172 ++
      originalWitnessWindow172To196 ++
      originalWitnessWindow196To220 ++
      originalWitnessWindow220To244 ++
      originalWitnessWindow244To268 ++
      originalWitnessWindow268To292 ++
      originalWitnessWindow292To316 ++
      originalWitnessWindow316To340 ++
      originalWitnessWindow340To364 ++
      originalWitnessWindow364To388 ++
      originalWitnessWindow388To412 ++
      originalWitnessWindow412To426 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To001,
      originalWitnessesChecked001To002,
      originalWitnessesChecked002To003,
      originalWitnessesChecked003To004,
      originalWitnessesChecked004To028,
      originalWitnessesChecked028To052,
      originalWitnessesChecked052To076,
      originalWitnessesChecked076To100,
      originalWitnessesChecked100To124,
      originalWitnessesChecked124To148,
      originalWitnessesChecked148To172,
      originalWitnessesChecked172To196,
      originalWitnessesChecked196To220,
      originalWitnessesChecked220To244,
      originalWitnessesChecked244To268,
      originalWitnessesChecked268To292,
      originalWitnessesChecked292To316,
      originalWitnessesChecked316To340,
      originalWitnessesChecked340To364,
      originalWitnessesChecked364To388,
      originalWitnessesChecked388To412,
      originalWitnessesChecked412To426, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 31
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027
