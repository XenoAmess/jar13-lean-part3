module

public import R865MarkedCore164Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial164MaskPermissionsTreeWindow009
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[17, 18, 19, 25, 27, 32], [1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 39, 41, 42, 43, 47, 50, 51, 52, 53, 55, 57, 58, 63, 65, 67, 68, 77, 79, 82, 83], #[0, 2, 4, 2127005243934606, 0, 0, 0, 128, 9671425003942586378879232, 36893488147419103744, 2111062325331840, 2048, 4096, 9007199254749184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 9011597301252096, 2127005243932672, 0, 0, 0, 2111062325329920, 0, 0, 2111062325329920, 2251799813685248, 4503599627370496, 9007199254740992, 0, 36028797018963968, 0, 295292020367428681728, 37181718523570814976, 0, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 15262716323319756718342530, 0, 10275888057867288098898178, 0, 0, 14507137505913879568318848, 9671425003942586378879232, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness017
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017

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
    ((certificate.witnesses.toList.drop 17).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 17).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness017

def originalWitnessWindow017To018 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[17, 19, 20, 23, 25, 28], [2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 39, 42, 43, 47, 50, 51, 53, 54, 55, 58, 59, 60, 62, 63, 65, 67, 69], #[0, 0, 4, 8, 1417553018711137340632, 0, 1259566743782980338760, 128, 0, 36893488147419103744, 1125899906843648, 2048, 0, 8192, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 9011597301252096, 8796093022208, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 2251799813685248, 0, 9007199254740992, 18014398509481984, 36028797018963968, 0, 0, 288230376151711744, 1259566743782980321280, 1417553018711137320960, 0, 1259566743782980321280, 46116860184273879040, 0, 36893488147419103232, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018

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
    ((certificate.witnesses.toList.drop 18).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 18).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness018

def originalWitnessWindow018To019 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[13, 17, 23, 25], [2, 3, 4, 5, 6, 7, 9, 10, 39, 42, 43, 44, 45, 47, 50, 55, 58, 59, 60, 62, 63, 65], #[0, 0, 4, 8, 16, 35184372088864, 4611686018427387968, 128, 0, 36893488147419103744, 1125899906843648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 39582418599936, 1134695999864832, 52776558133248, 35184372088832, 0, 1266637395197952, 0, 0, 1125899906842624, 0, 0, 0, 0, 36028797018963968, 0, 0, 37181718523570814976, 5188146770730811392, 5764607523034234880, 0, 4611686018427387904, 46116860184273879040, 0, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019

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
    ((certificate.witnesses.toList.drop 19).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 19).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness019

def originalWitnessWindow019To020 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[17, 18, 24, 29], [1, 3, 7, 8, 10, 11, 12, 14, 39, 41, 43, 47, 50, 51, 52, 55, 57, 59, 63, 64, 67, 70], #[0, 2, 0, 8, 0, 0, 0, 128, 18446744073709551872, 0, 1125899906843648, 2048, 4503599627374592, 0, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 0, 1134695999864832, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 18590859261785407488, 0, 1181168081469714726912, 0, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020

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
    ((certificate.witnesses.toList.drop 20).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 20).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness020

def originalWitnessWindow020To021 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[15, 20, 26, 27], [1, 3, 7, 8, 10, 11, 12, 14, 39, 41, 43, 47, 48, 51, 54, 55, 57, 59, 63, 66, 67, 68], #[0, 2, 0, 8, 0, 0, 0, 128, 281474976710912, 0, 73786976294838207488, 2048, 295147905179352829952, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 0, 18023194602504192, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 295292020367428681728, 0, 74363437047141629952, 0, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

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
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[7, 9, 15, 19], [1, 2, 7, 8, 9, 11, 12, 13, 23, 25, 26, 31, 33, 35, 36, 39, 41, 42, 47, 48, 51, 53], #[0, 2, 4, 0, 0, 0, 0, 128, 281474976710912, 8589935104, 0, 2048, 68719480832, 9007199254749184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 68753031168, 8657043456, 0, 0, 0, 0, 10737418240, 0, 8589934592, 0, 103079215104, 68719476736, 0, 0, 549755813888, 0, 283673999966208, 9011597301252096, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022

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
    ((certificate.witnesses.toList.drop 22).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 22).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness022

def originalWitnessWindow022To023 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[14, 15, 18, 26, 27, 29], [1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 39, 41, 43, 44, 46, 47, 48, 51, 52, 55, 57, 59, 63, 66, 67, 68, 70], #[0, 2, 0, 8, 21630142497443032, 0, 19219463253541960, 128, 281474976710912, 0, 73786976294838207488, 2048, 4096, 0, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 2199023255552, 0, 19219463253524480, 21630142497423360, 0, 19219463253524480, 422212465065984, 281474976710656, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 295292020367428681728, 0, 576460752303423488, 0, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023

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
    ((certificate.witnesses.toList.drop 23).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 23).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness023

def originalWitnessWindow023To024 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[15, 19, 26, 27, 28, 33], [1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 39, 41, 42, 47, 48, 51, 53, 55, 57, 58, 59, 63, 66, 67, 68, 69, 77, 80, 82, 84], #[0, 2, 4, 139395415666371594126, 0, 0, 0, 128, 281474976710912, 19342850007885172757758464, 138350580552821639040, 2048, 295147905179352829952, 8192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 9011597301252096, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 0, 295292020367428681728, 590584040734857363456, 139395415666371592192, 0, 0, 0, 138350580552821637120, 0, 0, 138350580552821637120, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 25538604381187044817240708, 0, 0, 20551776115734576197796356, 0, 24178562509856465947198080, 0, 19342850007885172757758464, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024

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
    ((certificate.witnesses.toList.drop 24).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 24).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness024

def originalWitnessWindow024To025 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[16, 18, 26, 27, 28, 32], [1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 39, 41, 42, 47, 49, 51, 52, 55, 57, 58, 59, 63, 66, 67, 68, 69, 77, 79, 82, 83], #[0, 2, 4, 139395415666371594126, 0, 0, 0, 128, 9671425003942586378879232, 562949953421824, 138350580552821639040, 2048, 4096, 590295810358705659904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 567347999932416, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 295292020367428681728, 590584040734857363456, 139395415666371592192, 0, 0, 0, 138350580552821637120, 0, 0, 138350580552821637120, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 15262716323319756718342530, 0, 10275888057867288098898178, 0, 0, 14507137505913879568318848, 9671425003942586378879232, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025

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
    ((certificate.witnesses.toList.drop 25).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 25).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness025

def originalWitnessWindow025To026 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[16, 18, 24, 28], [1, 2, 7, 8, 9, 11, 12, 13, 39, 41, 42, 47, 49, 51, 52, 55, 57, 58, 63, 64, 67, 69], #[0, 2, 4, 0, 0, 0, 0, 128, 18446744073709551872, 562949953421824, 0, 2048, 4503599627374592, 590295810358705659904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 567347999932416, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 18590859261785407488, 590584040734857363456, 0, 0, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026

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
    ((certificate.witnesses.toList.drop 26).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 26).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness026

def originalWitnessWindow026To027 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[13, 20, 23, 28], [2, 3, 4, 5, 6, 11, 13, 14, 39, 42, 43, 44, 45, 51, 54, 55, 58, 59, 60, 62, 67, 69], #[0, 0, 4, 8, 16, 35184372088864, 4611686018427387968, 0, 0, 0, 0, 2048, 0, 590295810358705659904, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 39582418599936, 18023194602504192, 52776558133248, 35184372088832, 0, 0, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 0, 590584040734857363456, 5188146770730811392, 5764607523034234880, 0, 4611686018427387904, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[27]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness027
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027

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
    ((certificate.witnesses.toList.drop 27).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 27).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness027

def originalWitnessWindow027To028 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[5, 10, 22, 29], [2, 3, 4, 5, 6, 11, 13, 14, 23, 26, 27, 28, 30, 35, 37, 55, 58, 59, 60, 61, 67, 70], #[0, 0, 4, 8, 16, 2305843009213693984, 1073741888, 0, 0, 0, 0, 2048, 0, 137438961664, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 137506062336, 1207959552, 1342177280, 0, 1073741824, 0, 0, 0, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 2594073385365405696, 1181168081469714726912, 3458764513820540928, 2305843009213693952, 0, 0, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[28]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness028
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028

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
    ((certificate.witnesses.toList.drop 28).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 28).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness028

def originalWitnessWindow028To029 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[8, 9, 17, 18, 20, 32], [1, 3, 7, 8, 10, 11, 12, 14, 23, 25, 27, 31, 34, 35, 36, 39, 41, 43, 47, 50, 51, 52, 54, 77, 79, 82, 83], #[0, 2, 0, 8, 0, 0, 0, 128, 9671425003942586378879232, 0, 1024, 2048, 4096, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 68753031168, 0, 17314086912, 0, 0, 0, 19327352832, 0, 0, 17179869184, 103079215104, 68719476736, 0, 0, 549755813888, 0, 4505798650626048, 0, 8796093022208, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 2251799813685248, 4503599627370496, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15262716323319756718342530, 0, 10275888057867288098898178, 0, 0, 14507137505913879568318848, 9671425003942586378879232, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[29]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness029
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029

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
    ((certificate.witnesses.toList.drop 29).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 29).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness029

def originalWitnessWindow029To030 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[8, 9, 15, 20], [1, 3, 7, 8, 10, 11, 12, 14, 23, 25, 27, 31, 34, 35, 36, 39, 41, 43, 47, 48, 51, 54], #[0, 2, 0, 8, 0, 0, 0, 128, 281474976710912, 0, 17179870208, 2048, 68719480832, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 68753031168, 0, 17314086912, 0, 0, 0, 19327352832, 0, 0, 17179869184, 103079215104, 68719476736, 0, 0, 549755813888, 0, 283673999966208, 0, 18023194602504192, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[30]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness030
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030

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
    ((certificate.witnesses.toList.drop 30).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 30).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness030

def originalWitnessWindow030To031 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[10, 13, 15, 18, 25, 27], [1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 23, 26, 35, 37, 39, 41, 42, 44, 45, 47, 48, 51, 52, 55, 57, 58, 63, 65, 67, 68], #[0, 2, 4, 0, 12020410870672052, 9609731626770980, 0, 128, 281474976710912, 36893488147419103744, 0, 2048, 4096, 590304817695399354368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 738205286240297691140, 0, 0, 590593052469664686084, 0, 0, 0, 0, 0, 0, 0, 0, 737881022119249192960, 0, 590304817695399354368, 0, 549755813888, 0, 2199023255552, 9609731626762240, 0, 12020410870661120, 9609731626762240, 0, 422212465065984, 281474976710656, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 295292020367428681728, 37181718523570814976, 0, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[31]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness031
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031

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
    ((certificate.witnesses.toList.drop 31).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 31).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness031

def originalWitnessWindow031To032 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 31).take 1

theorem originalWitnessesChecked031To032 :
    (originalWitnessWindow031To032).all originalWitnessChecker = true :=
  OriginalBitwiseWitness031.archivedCoordinatePassed

#print axioms originalWitnessesChecked031To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[11, 14, 15, 18, 26, 27], [1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 23, 27, 35, 38, 39, 41, 43, 44, 46, 47, 48, 51, 52, 55, 57, 59, 63, 66, 67, 68], #[0, 2, 0, 8, 21630142497443032, 0, 19219463253541960, 128, 281474976710912, 0, 73786976294838207488, 2048, 4096, 0, 1180609635390798708736, 0, 0, 0, 0, 0, 0, 0, 0, 1328798338709962377224, 0, 0, 0, 1181186104939329372168, 0, 0, 0, 0, 0, 0, 0, 1328185839814648547328, 0, 0, 1180609635390798708736, 549755813888, 0, 2199023255552, 0, 19219463253524480, 21630142497423360, 0, 19219463253524480, 422212465065984, 281474976710656, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 295292020367428681728, 0, 74363437047141629952, 0, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[32]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness032
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032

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
    ((certificate.witnesses.toList.drop 32).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 32).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness032

def originalWitnessWindow032To033 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 32).take 1

theorem originalWitnessesChecked032To033 :
    (originalWitnessWindow032To033).all originalWitnessChecker = true :=
  OriginalBitwiseWitness032.archivedCoordinatePassed

#print axioms originalWitnessesChecked032To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[14, 19, 22, 29], [2, 3, 4, 5, 6, 11, 13, 14, 39, 42, 43, 44, 46, 51, 53, 55, 58, 59, 60, 61, 67, 70], #[0, 0, 4, 8, 16, 2305843009213693984, 70368744177728, 0, 0, 0, 0, 2048, 0, 9007199254749184, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 9011597301252096, 79164837199872, 87960930222080, 0, 70368744177664, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 0, 0, 2594073385365405696, 1181168081469714726912, 3458764513820540928, 2305843009213693952, 0, 0, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[33]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness033
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033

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
    ((certificate.witnesses.toList.drop 33).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 33).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness033

def originalWitnessWindow033To034 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 33).take 1

theorem originalWitnessesChecked033To034 :
    (originalWitnessWindow033To034).all originalWitnessChecker = true :=
  OriginalBitwiseWitness033.archivedCoordinatePassed

#print axioms originalWitnessesChecked033To034

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[15, 19, 25, 27], [1, 2, 7, 8, 9, 11, 12, 13, 39, 41, 42, 47, 48, 51, 53, 55, 57, 58, 63, 65, 67, 68], #[0, 2, 4, 0, 0, 0, 0, 128, 281474976710912, 36893488147419103744, 0, 2048, 295147905179352829952, 9007199254749184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 9011597301252096, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 0, 295292020367428681728, 37181718523570814976, 0, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[34]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness034
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034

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
    ((certificate.witnesses.toList.drop 34).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 34).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness034

def originalWitnessWindow034To035 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 34).take 1

theorem originalWitnessesChecked034To035 :
    (originalWitnessWindow034To035).all originalWitnessChecker = true :=
  OriginalBitwiseWitness034.archivedCoordinatePassed

#print axioms originalWitnessesChecked034To035

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[16, 20, 26, 28], [2, 3, 7, 9, 10, 11, 13, 14, 39, 42, 43, 47, 49, 51, 54, 55, 58, 59, 63, 66, 67, 69], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 562949953421824, 73786976294838207488, 2048, 0, 590295810358705659904, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 567347999932416, 18023194602504192, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 0, 590584040734857363456, 74363437047141629952, 0, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035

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
    ((certificate.witnesses.toList.drop 35).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 35).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness035

def originalWitnessWindow035To036 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 89 36 := ⟨[14, 15, 18, 24, 29, 34], [1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 39, 41, 43, 44, 46, 47, 48, 51, 52, 55, 57, 59, 63, 64, 67, 70, 77, 81, 82, 85], #[0, 2, 0, 8, 21630142497443032, 0, 19219463253541960, 128, 256, 0, 38685700015770345515516928, 2048, 4503599627374592, 0, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 2199023255552, 0, 19219463253524480, 21630142497423360, 0, 19219463253524480, 422212465065984, 281474976710656, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 18590859261785407488, 0, 1181168081469714726912, 0, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 46090380496921621015037064, 0, 0, 0, 41103552231469152395592712, 43521412517741638704956544, 0, 0, 38685700015770345515516928, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 89) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 89).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036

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
    ((certificate.witnesses.toList.drop 36).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 36).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness036

def originalWitnessWindow036To037 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow037To061 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 37).take 24

theorem originalWitnessesChecked037To061 :
    (originalWitnessWindow037To061).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked037To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow061To085 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 61).take 24

theorem originalWitnessesChecked061To085 :
    (originalWitnessWindow061To085).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked061To085

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow085To109 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 85).take 24

theorem originalWitnessesChecked085To109 :
    (originalWitnessWindow085To109).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked085To109

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow109To133 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 109).take 24

theorem originalWitnessesChecked109To133 :
    (originalWitnessWindow109To133).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked109To133

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow133To157 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 133).take 24

theorem originalWitnessesChecked133To157 :
    (originalWitnessWindow133To157).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked133To157

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow157To181 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 157).take 24

theorem originalWitnessesChecked157To181 :
    (originalWitnessWindow157To181).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked157To181

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow181To205 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 181).take 24

theorem originalWitnessesChecked181To205 :
    (originalWitnessWindow181To205).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked181To205

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow205To229 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 205).take 24

theorem originalWitnessesChecked205To229 :
    (originalWitnessWindow205To229).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked205To229

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow229To253 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 229).take 24

theorem originalWitnessesChecked229To253 :
    (originalWitnessWindow229To253).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked229To253

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow253To277 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 253).take 24

theorem originalWitnessesChecked253To277 :
    (originalWitnessWindow253To277).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked253To277

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow277To301 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 277).take 24

theorem originalWitnessesChecked277To301 :
    (originalWitnessWindow277To301).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked277To301

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow301To316 :
    List (BaseCocycleCoordinateWitness 13 89 36) :=
  (certificate.witnesses.toList.drop 301).take 15

theorem originalWitnessesChecked301To316 :
    (originalWitnessWindow301To316).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked301To316

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164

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
      originalWitnessWindow024To025 ++
      originalWitnessWindow025To026 ++
      originalWitnessWindow026To027 ++
      originalWitnessWindow027To028 ++
      originalWitnessWindow028To029 ++
      originalWitnessWindow029To030 ++
      originalWitnessWindow030To031 ++
      originalWitnessWindow031To032 ++
      originalWitnessWindow032To033 ++
      originalWitnessWindow033To034 ++
      originalWitnessWindow034To035 ++
      originalWitnessWindow035To036 ++
      originalWitnessWindow036To037 ++
      originalWitnessWindow037To061 ++
      originalWitnessWindow061To085 ++
      originalWitnessWindow085To109 ++
      originalWitnessWindow109To133 ++
      originalWitnessWindow133To157 ++
      originalWitnessWindow157To181 ++
      originalWitnessWindow181To205 ++
      originalWitnessWindow205To229 ++
      originalWitnessWindow229To253 ++
      originalWitnessWindow253To277 ++
      originalWitnessWindow277To301 ++
      originalWitnessWindow301To316 := by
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
      originalWitnessesChecked024To025,
      originalWitnessesChecked025To026,
      originalWitnessesChecked026To027,
      originalWitnessesChecked027To028,
      originalWitnessesChecked028To029,
      originalWitnessesChecked029To030,
      originalWitnessesChecked030To031,
      originalWitnessesChecked031To032,
      originalWitnessesChecked032To033,
      originalWitnessesChecked033To034,
      originalWitnessesChecked034To035,
      originalWitnessesChecked035To036,
      originalWitnessesChecked036To037,
      originalWitnessesChecked037To061,
      originalWitnessesChecked061To085,
      originalWitnessesChecked085To109,
      originalWitnessesChecked109To133,
      originalWitnessesChecked133To157,
      originalWitnessesChecked157To181,
      originalWitnessesChecked181To205,
      originalWitnessesChecked205To229,
      originalWitnessesChecked229To253,
      originalWitnessesChecked253To277,
      originalWitnessesChecked277To301,
      originalWitnessesChecked301To316, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 36
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164
