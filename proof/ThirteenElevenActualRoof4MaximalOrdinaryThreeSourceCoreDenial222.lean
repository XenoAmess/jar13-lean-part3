module

public import R865MarkedCore222Part002
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial222MaskPermissionsClauses
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 96 28 := ⟨[10, 13, 16, 17, 19, 22], [2, 3, 7, 8, 9, 10, 11, 12, 24, 27, 35, 36, 38, 41, 42, 46, 47, 49, 51, 52, 55, 56, 60, 61, 62, 63, 65, 66, 67, 69, 70, 78, 79, 81, 82], #[0, 0, 4, 8, 0, 0, 0, 128, 256, 4611686018427388416, 1024, 4912460181675190773614592, 4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8289773138136122190277636, 0, 0, 5526515434431830504310788, 0, 0, 0, 0, 0, 0, 0, 7368690272512786160421888, 4912460181675190773614592, 0, 274877906944, 0, 0, 142936511610880, 2256197860196352, 0, 0, 0, 211106232532992, 140737488355328, 0, 2814749767106560, 0, 2251799813685248, 4503599627370496, 0, 0, 2341871806232657920, 72057594037927936, 0, 0, 0, 1152921504606846976, 2305843009213693952, 4611686018427387904, 46116860184273879040, 0, 36893488147419103232, 8289773138136122190277636, 5526515434431830504310788, 0, 7368690272512786160421888, 4912460181675190773614592, 0, 0, 0, 0, 0, 0, 0, 8289773138136122190277636, 5526515434431830504310788, 0, 7368690272512786160421888, 4912460181675190773614592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 96) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 96).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness002
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002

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
    ((certificate.witnesses.toList.drop 2).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 2).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness002

def originalWitnessWindow002To003 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 2).take 1

theorem originalWitnessesChecked002To003 :
    (originalWitnessWindow002To003).all originalWitnessChecker = true :=
  OriginalBitwiseWitness002.archivedCoordinatePassed

#print axioms originalWitnessesChecked002To003

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 96 28 := ⟨[10, 13, 17, 18], [2, 3, 7, 8, 9, 10, 11, 12, 38, 41, 42, 46, 47, 49, 51, 52, 55, 56, 60, 62, 63, 64], #[0, 0, 4, 8, 0, 0, 0, 128, 140737488355584, 4611686018427388416, 1024, 18446744073709553664, 2251799813689344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 142936511610880, 2256197860196352, 0, 0, 0, 211106232532992, 140737488355328, 0, 2814749767106560, 0, 2251799813685248, 4503599627370496, 0, 0, 18482772870728515584, 4683743612465315840, 0, 0, 0, 5764607523034234880, 0, 4611686018427387904, 27670116110564327424, 18446744073709551616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 96) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 96).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness003
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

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
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 3).take 1

theorem originalWitnessesChecked003To004 :
    (originalWitnessWindow003To004).all originalWitnessChecker = true :=
  OriginalBitwiseWitness003.archivedCoordinatePassed

#print axioms originalWitnessesChecked003To004

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 96 28 := ⟨[10, 11, 13, 16, 19, 22], [2, 3, 7, 8, 9, 10, 11, 12, 24, 27, 35, 36, 38, 41, 42, 46, 47, 48, 49, 51, 52, 55, 56, 60, 61, 63, 65, 66, 67, 69, 70, 78, 79, 81, 82], #[0, 0, 4, 8, 0, 0, 0, 128, 256, 281474976711168, 1024, 4912460181675190773614592, 4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8289773138136122190277636, 0, 0, 5526515434431830504310788, 0, 0, 0, 0, 0, 0, 0, 7368690272512786160421888, 4912460181675190773614592, 0, 274877906944, 0, 0, 142936511610880, 4398046511104, 0, 0, 0, 70368744177664, 140737488355328, 281474976710656, 2814749767106560, 0, 2251799813685248, 4503599627370496, 0, 0, 2341871806232657920, 36965545741457031168, 0, 0, 0, 3458764513820540928, 2305843009213693952, 0, 46116860184273879040, 0, 36893488147419103232, 8289773138136122190277636, 5526515434431830504310788, 0, 7368690272512786160421888, 4912460181675190773614592, 0, 0, 0, 0, 0, 0, 0, 8289773138136122190277636, 5526515434431830504310788, 0, 7368690272512786160421888, 4912460181675190773614592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 96) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 96).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004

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
    ((certificate.witnesses.toList.drop 4).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 4).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness004

def originalWitnessWindow004To005 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 4).take 1

theorem originalWitnessesChecked004To005 :
    (originalWitnessWindow004To005).all originalWitnessChecker = true :=
  OriginalBitwiseWitness004.archivedCoordinatePassed

#print axioms originalWitnessesChecked004To005

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness005
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 96 28 := ⟨[11, 12, 16, 17, 18, 23], [2, 3, 7, 8, 9, 10, 11, 12, 24, 28, 35, 37, 38, 41, 42, 46, 48, 49, 50, 52, 55, 56, 60, 61, 62, 63, 64, 66, 68, 69, 71, 78, 80, 81, 83], #[0, 0, 4, 8, 0, 0, 0, 128, 2305843009213694208, 512, 1024, 2048, 9824920363350381547229184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13816288572567952694588424, 0, 0, 0, 11053030868863661008621576, 0, 0, 0, 0, 0, 0, 12281150454187976934036480, 0, 9824920363350381547229184, 274877906944, 0, 0, 1128098930098176, 285873023221760, 0, 0, 0, 351843720888320, 0, 281474976710656, 1688849860263936, 1125899906842624, 0, 4503599627370496, 0, 0, 36028797018963968, 4683743612465315840, 0, 0, 0, 1152921504606846976, 2305843009213693952, 4611686018427387904, 27670116110564327424, 18446744073709551616, 0, 13816288572567952694588424, 0, 11053030868863661008621576, 12281150454187976934036480, 0, 9824920363350381547229184, 0, 0, 0, 0, 0, 0, 13816288572567952694588424, 0, 11053030868863661008621576, 12281150454187976934036480, 0, 9824920363350381547229184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[5]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 96) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 96).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness005
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness005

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
    ((certificate.witnesses.toList.drop 5).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 5).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness005

def originalWitnessWindow005To006 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 5).take 1

theorem originalWitnessesChecked005To006 :
    (originalWitnessWindow005To006).all originalWitnessChecker = true :=
  OriginalBitwiseWitness005.archivedCoordinatePassed

#print axioms originalWitnessesChecked005To006

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow006To030 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 6).take 24

theorem originalWitnessesChecked006To030 :
    (originalWitnessWindow006To030).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked006To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow030To054 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 30).take 24

theorem originalWitnessesChecked030To054 :
    (originalWitnessWindow030To054).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked030To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow054To078 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 54).take 24

theorem originalWitnessesChecked054To078 :
    (originalWitnessWindow054To078).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked054To078

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow078To102 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 78).take 24

theorem originalWitnessesChecked078To102 :
    (originalWitnessWindow078To102).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked078To102

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow102To126 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 102).take 24

theorem originalWitnessesChecked102To126 :
    (originalWitnessWindow102To126).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked102To126

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow126To150 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 126).take 24

theorem originalWitnessesChecked126To150 :
    (originalWitnessWindow126To150).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked126To150

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow150To174 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 150).take 24

theorem originalWitnessesChecked150To174 :
    (originalWitnessWindow150To174).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked150To174

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow174To198 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 174).take 24

theorem originalWitnessesChecked174To198 :
    (originalWitnessWindow174To198).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked174To198

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow198To222 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 198).take 24

theorem originalWitnessesChecked198To222 :
    (originalWitnessWindow198To222).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked198To222

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow222To246 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 222).take 24

theorem originalWitnessesChecked222To246 :
    (originalWitnessWindow222To246).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked222To246

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow246To270 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 246).take 24

theorem originalWitnessesChecked246To270 :
    (originalWitnessWindow246To270).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked246To270

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow270To283 :
    List (BaseCocycleCoordinateWitness 13 96 28) :=
  (certificate.witnesses.toList.drop 270).take 13

theorem originalWitnessesChecked270To283 :
    (originalWitnessWindow270To283).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked270To283

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222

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
      originalWitnessWindow006To030 ++
      originalWitnessWindow030To054 ++
      originalWitnessWindow054To078 ++
      originalWitnessWindow078To102 ++
      originalWitnessWindow102To126 ++
      originalWitnessWindow126To150 ++
      originalWitnessWindow150To174 ++
      originalWitnessWindow174To198 ++
      originalWitnessWindow198To222 ++
      originalWitnessWindow222To246 ++
      originalWitnessWindow246To270 ++
      originalWitnessWindow270To283 := by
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
      originalWitnessesChecked006To030,
      originalWitnessesChecked030To054,
      originalWitnessesChecked054To078,
      originalWitnessesChecked078To102,
      originalWitnessesChecked102To126,
      originalWitnessesChecked126To150,
      originalWitnessesChecked150To174,
      originalWitnessesChecked174To198,
      originalWitnessesChecked198To222,
      originalWitnessesChecked222To246,
      originalWitnessesChecked246To270,
      originalWitnessesChecked270To283, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 28
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222
