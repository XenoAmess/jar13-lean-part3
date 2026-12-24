module

public import R865MarkedCore014Part002
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial014MaskPermissionsClauses
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 77 30 := ⟨[11, 12, 14, 19, 21, 22], [3, 4, 5, 6, 7, 8, 10, 11, 33, 37, 38, 39, 40, 41, 42, 44, 46, 50, 51, 52, 54, 55, 57, 58], #[0, 0, 0, 8, 16, 32, 1099511627840, 128, 256, 0, 1024, 288230376151713792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 137438953472, 2473901162496, 549755813888, 1099511627776, 2199023255552, 21990232555520, 0, 17592186044416, 0, 70368744177664, 0, 0, 0, 145241087982698496, 2251799813685248, 22517998136852480, 0, 18014398509481984, 36028797018963968, 0, 144115188075855872, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[7]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness007
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007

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
    ((certificate.witnesses.toList.drop 7).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 7).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness007

def originalWitnessWindow007To008 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 7).take 1

theorem originalWitnessesChecked007To008 :
    (originalWitnessWindow007To008).all originalWitnessChecker = true :=
  OriginalBitwiseWitness007.archivedCoordinatePassed

#print axioms originalWitnessesChecked007To008

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow008To032 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 8).take 24

theorem originalWitnessesChecked008To032 :
    (originalWitnessWindow008To032).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked008To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow032To056 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 32).take 24

theorem originalWitnessesChecked032To056 :
    (originalWitnessWindow032To056).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked032To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow056To080 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 56).take 24

theorem originalWitnessesChecked056To080 :
    (originalWitnessWindow056To080).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked056To080

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow080To104 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 80).take 24

theorem originalWitnessesChecked080To104 :
    (originalWitnessWindow080To104).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked080To104

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow104To128 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 104).take 24

theorem originalWitnessesChecked104To128 :
    (originalWitnessWindow104To128).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked104To128

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow128To152 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 128).take 24

theorem originalWitnessesChecked128To152 :
    (originalWitnessWindow128To152).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked128To152

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow152To176 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 152).take 24

theorem originalWitnessesChecked152To176 :
    (originalWitnessWindow152To176).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked152To176

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow176To200 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 176).take 24

theorem originalWitnessesChecked176To200 :
    (originalWitnessWindow176To200).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked176To200

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow200To224 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 200).take 24

theorem originalWitnessesChecked200To224 :
    (originalWitnessWindow200To224).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked200To224

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow224To248 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 224).take 24

theorem originalWitnessesChecked224To248 :
    (originalWitnessWindow224To248).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked224To248

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow248To272 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 248).take 24

theorem originalWitnessesChecked248To272 :
    (originalWitnessWindow248To272).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked248To272

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow272To296 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 272).take 24

theorem originalWitnessesChecked272To296 :
    (originalWitnessWindow272To296).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked272To296

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow296To319 :
    List (BaseCocycleCoordinateWitness 13 77 30) :=
  (certificate.witnesses.toList.drop 296).take 23

theorem originalWitnessesChecked296To319 :
    (originalWitnessWindow296To319).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked296To319

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014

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
      originalWitnessWindow008To032 ++
      originalWitnessWindow032To056 ++
      originalWitnessWindow056To080 ++
      originalWitnessWindow080To104 ++
      originalWitnessWindow104To128 ++
      originalWitnessWindow128To152 ++
      originalWitnessWindow152To176 ++
      originalWitnessWindow176To200 ++
      originalWitnessWindow200To224 ++
      originalWitnessWindow224To248 ++
      originalWitnessWindow248To272 ++
      originalWitnessWindow272To296 ++
      originalWitnessWindow296To319 := by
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
      originalWitnessesChecked008To032,
      originalWitnessesChecked032To056,
      originalWitnessesChecked056To080,
      originalWitnessesChecked080To104,
      originalWitnessesChecked104To128,
      originalWitnessesChecked128To152,
      originalWitnessesChecked152To176,
      originalWitnessesChecked176To200,
      originalWitnessesChecked200To224,
      originalWitnessesChecked224To248,
      originalWitnessesChecked248To272,
      originalWitnessesChecked272To296,
      originalWitnessesChecked296To319, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 30
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014
