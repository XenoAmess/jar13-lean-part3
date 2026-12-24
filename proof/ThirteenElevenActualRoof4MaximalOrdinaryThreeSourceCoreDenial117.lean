module

public import R865MarkedCore117Part002
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial117MaskPermissionsClauses
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 97 28 := ⟨[9, 14, 15, 18, 19, 27], [1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 29, 31, 32, 33, 34, 36, 39, 42, 43, 44, 47, 48, 49, 52, 53, 59, 62, 63, 64, 67, 68, 69, 72, 73, 74, 77, 78, 79, 89, 93, 94, 96], #[0, 549218943487, 4, 8, 16, 0, 532575945200, 4503599627370624, 9007199254741248, 19498784947213592166912, 0, 0, 155990279577708737335296, 311980559155417474670592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 549218942976, 155838093939100633530368, 311676187878201267060736, 532575944704, 0, 532575944704, 0, 0, 19479761742387579191296, 0, 0, 155838093939100633530368, 311676187878201267060736, 17592186044416, 0, 0, 4644337115725824, 9288674231451648, 562949953421312, 0, 0, 4503599627370496, 9007199254740992, 0, 0, 0, 0, 0, 19023204826012975616, 0, 0, 155990279577704442368000, 311980559155408884736000, 19498784947213055296000, 0, 0, 155990279577704442368000, 311980559155408884736000, 19479761742387042320384, 0, 0, 155838093939096338563072, 311676187878192677126144, 19479761742387042320384, 0, 0, 155838093939096338563072, 311676187878192677126144, 79846528071555666770200100864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110176059623767378469398265359, 0, 0, 0, 89750048385839254327160471552, 99653569289841100774988332544, 0, 79846528071555666770200100864]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 97) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 97).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness006
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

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
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 6).take 1

theorem originalWitnessesChecked006To007 :
    (originalWitnessWindow006To007).all originalWitnessChecker = true :=
  OriginalBitwiseWitness006.archivedCoordinatePassed

#print axioms originalWitnessesChecked006To007

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 97 28 := ⟨[11, 12, 16, 23], [0, 3, 4, 5, 8, 9, 10, 13, 29, 30, 33, 34, 38, 39, 40, 44, 45, 48, 49, 50, 54, 58, 59, 60, 63, 64, 65, 68, 69, 70, 74, 75, 79, 83, 84, 88], #[1, 0, 0, 8, 16, 1125899906842656, 0, 0, 274877907200, 19023204826012975616, 38997569894426110592000, 0, 0, 319156721037769694481752064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 38959523484775158382592, 0, 0, 283467841536, 292057776128, 0, 0, 0, 274877906944, 58439285227161126961152, 38959523484774084640768, 0, 0, 0, 17592186044416, 1161084278931456, 0, 0, 319156416666773953250852864, 1688849860263936, 1125899906842624, 0, 0, 0, 339103692708148258166276096, 0, 0, 0, 319156416666492478274142208, 19023204826012975616, 38997569894426110592000, 0, 0, 319156721037769694481752064, 19023204826012975616, 38997569894426110592000, 0, 0, 319156721037769694481752064, 58439285227161126961152, 38959523484774084640768, 0, 0, 0, 58439285227161126961152, 38959523484774084640768, 0, 0, 0, 339103692708148258166276096, 0, 0, 0, 319156416666492478274142208, 339103692708148258166276096, 0, 0, 0, 319156416666492478274142208, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[7]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 97) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 97).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness007
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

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
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 7).take 1

theorem originalWitnessesChecked007To008 :
    (originalWitnessWindow007To008).all originalWitnessChecker = true :=
  OriginalBitwiseWitness007.archivedCoordinatePassed

#print axioms originalWitnessesChecked007To008

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow008To032 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 8).take 24

theorem originalWitnessesChecked008To032 :
    (originalWitnessWindow008To032).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked008To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow032To056 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 32).take 24

theorem originalWitnessesChecked032To056 :
    (originalWitnessWindow032To056).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked032To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow056To080 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 56).take 24

theorem originalWitnessesChecked056To080 :
    (originalWitnessWindow056To080).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked056To080

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow080To104 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 80).take 24

theorem originalWitnessesChecked080To104 :
    (originalWitnessWindow080To104).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked080To104

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow104To128 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 104).take 24

theorem originalWitnessesChecked104To128 :
    (originalWitnessWindow104To128).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked104To128

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow128To152 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 128).take 24

theorem originalWitnessesChecked128To152 :
    (originalWitnessWindow128To152).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked128To152

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow152To176 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 152).take 24

theorem originalWitnessesChecked152To176 :
    (originalWitnessWindow152To176).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked152To176

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow176To200 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 176).take 24

theorem originalWitnessesChecked176To200 :
    (originalWitnessWindow176To200).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked176To200

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow200To224 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 200).take 24

theorem originalWitnessesChecked200To224 :
    (originalWitnessWindow200To224).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked200To224

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow224To248 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 224).take 24

theorem originalWitnessesChecked224To248 :
    (originalWitnessWindow224To248).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked224To248

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow248To254 :
    List (BaseCocycleCoordinateWitness 12 97 28) :=
  (certificate.witnesses.toList.drop 248).take 6

theorem originalWitnessesChecked248To254 :
    (originalWitnessWindow248To254).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked248To254

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117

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
      originalWitnessWindow248To254 := by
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
      originalWitnessesChecked248To254, Bool.and_self]

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 28
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117
