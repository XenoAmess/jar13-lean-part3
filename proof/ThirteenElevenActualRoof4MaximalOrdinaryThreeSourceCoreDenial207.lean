module

public import R865MarkedCore207Part007
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial207MaskPermissionsTreeWindow011
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore207Part008

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[18, 22, 23, 27, 30, 31], [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 46, 48, 49, 50, 51, 53, 55, 58, 59, 60, 63, 65, 66, 68, 69, 72, 73, 74], #[0, 2, 4, 542472648865615630, 16, 590295810358705651744, 9007199254741056, 0, 256, 9444732965739290427904, 18889465931478580855808, 540431955284463360, 1844575891129119538, 1229764173248864802, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 1229764173248856064, 9570149208162304, 542472648865611776, 11258999068426240, 0, 9007199254740992, 0, 540431955284459520, 0, 0, 540431955284459520, 1844575891129106432, 1229764173248856064, 0, 0, 9223372036854775808, 0, 36893488147419103232, 18963252907773419061248, 0, 885443715538058477568, 590295810358705651712, 0, 0, 4722366482869645213696, 9444732965739290427392, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038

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
    ((certificate.witnesses.toList.drop 38).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 38).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness038

def originalWitnessWindow038To039 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[9, 11, 28, 32], [2, 3, 4, 6, 7, 8, 10, 11, 29, 32, 33, 34, 37, 38, 40, 63, 66, 67, 68, 70, 72, 75], #[0, 0, 4, 8, 16, 0, 1180591620717411303488, 137438953600, 256, 0, 1099511628800, 37778931862957161711616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 1103806595072, 146028888064, 154618822656, 0, 0, 137438953472, 1374389534720, 0, 1099511627776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 1254378597012249509888, 37926505815546838122496, 1475739525896764129280, 0, 1180591620717411303424, 0, 42501298345826806923264, 0, 0, 37778931862957161709568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039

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
    ((certificate.witnesses.toList.drop 39).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 39).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness039

def originalWitnessWindow039To040 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[8, 12, 29, 31], [2, 3, 4, 6, 7, 8, 10, 11, 29, 32, 33, 34, 36, 38, 41, 63, 66, 67, 68, 71, 72, 74], #[0, 0, 4, 8, 16, 0, 68719476800, 2361183241434822606976, 256, 0, 18889465931478580855808, 2199023257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 73014444032, 2207613190144, 85899345920, 0, 68719476736, 0, 2473901162496, 0, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 18963252907773419061248, 2508757194024499019776, 2656331146614175432704, 0, 0, 2361183241434822606848, 23611832414348226068480, 0, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040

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
    ((certificate.witnesses.toList.drop 40).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 40).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness040

def originalWitnessWindow040To041 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[12, 14, 19, 23, 27, 31], [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 29, 32, 33, 38, 41, 42, 44, 46, 48, 50, 51, 54, 59, 60, 63, 65, 66, 68, 69, 72, 74], #[0, 2, 4, 8, 16, 590295810358705651744, 0, 18014398509482112, 256, 0, 18889465931478580855808, 2199023257600, 4096, 1152921504606855168, 17592186060800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 17596481011712, 2207613190144, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 21990232555520, 0, 17592186044416, 0, 70368744177664, 0, 1153202979583557632, 0, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 1729382256910270464, 1152921504606846976, 0, 0, 9223372036854775808, 0, 627189298506124754944, 18963252907773419061248, 0, 885443715538058477568, 590295810358705651712, 0, 0, 23611832414348226068480, 0, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041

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
    ((certificate.witnesses.toList.drop 41).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 41).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness041

def originalWitnessWindow041To042 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[12, 13, 19, 24, 27, 31], [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 29, 31, 33, 38, 41, 42, 43, 46, 49, 50, 51, 54, 59, 61, 63, 65, 66, 68, 69, 72, 74], #[0, 2, 4, 8, 16, 590295810358705651744, 0, 18014398509482112, 256, 0, 18889465931478580855808, 2199023257600, 4096, 8796093030400, 2305843009213710336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 8798240505856, 0, 2207613190144, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 13194139533312, 8796093022208, 0, 0, 70368744177664, 0, 0, 2306405959167115264, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 9223372036854775808, 0, 627189298506124754944, 18963252907773419061248, 0, 885443715538058477568, 590295810358705651712, 0, 0, 23611832414348226068480, 0, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042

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
    ((certificate.witnesses.toList.drop 42).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 42).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness042

def originalWitnessWindow042To043 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[9, 10, 17, 22], [1, 3, 4, 5, 7, 8, 9, 11, 29, 31, 33, 34, 37, 38, 39, 46, 48, 50, 51, 52, 55, 58], #[0, 2, 0, 8, 16, 4503599627370528, 0, 137438953600, 256, 549755814400, 0, 288230376151713792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 551903297536, 0, 146028888064, 154618822656, 0, 0, 137438953472, 824633720832, 549755813888, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 4785074604081152, 0, 289356276058554368, 6755399441055744, 4503599627370496, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043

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
    ((certificate.witnesses.toList.drop 43).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 43).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness043

def originalWitnessWindow043To044 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[10, 15, 19, 21, 28, 33], [1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 15, 29, 31, 33, 38, 39, 42, 45, 46, 49, 50, 51, 54, 55, 57, 63, 65, 66, 68, 70, 76, 77], #[0, 2, 4, 8, 16, 0, 1180591620717411303488, 18014398509482112, 256, 549755814400, 144115188075856896, 0, 4096, 151115727451828646846464, 0, 35184372121600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 551903297536, 0, 35192962023424, 0, 0, 0, 0, 824633720832, 549755813888, 0, 0, 39582418599936, 0, 0, 35184372088832, 70368744177664, 0, 0, 144678138029277184, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 9223372036854775808, 0, 151152620939976065941504, 1254378597012249509888, 0, 1475739525896764129280, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 226673591177742970257408, 151115727451828646838272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044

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
    ((certificate.witnesses.toList.drop 44).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 44).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness044

def originalWitnessWindow044To045 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[12, 14, 19, 20, 28, 33], [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 29, 32, 33, 38, 41, 42, 44, 46, 48, 50, 51, 54, 55, 56, 63, 65, 66, 68, 70, 76, 77], #[0, 2, 4, 8, 16, 0, 1180591620717411303488, 18014398509482112, 256, 72057594037928448, 0, 2199023257600, 4096, 151115727451828646846464, 17592186060800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 17596481011712, 2207613190144, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 21990232555520, 0, 17592186044416, 0, 70368744177664, 0, 72339069014638592, 0, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 151152620939976065941504, 1254378597012249509888, 0, 1475739525896764129280, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 226673591177742970257408, 151115727451828646838272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045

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
    ((certificate.witnesses.toList.drop 45).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 45).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness045

def originalWitnessWindow045To046 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[12, 14, 18, 20, 29, 33], [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 29, 32, 33, 38, 41, 42, 44, 46, 48, 49, 51, 53, 55, 56, 63, 65, 67, 68, 71, 76, 77], #[0, 2, 4, 8, 16, 0, 9007199254741056, 2361183241434822606976, 256, 72057594037928448, 0, 2199023257600, 4096, 151115727451828646846464, 17592186060800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 17596481011712, 2207613190144, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 21990232555520, 0, 17592186044416, 0, 70368744177664, 0, 72339069014638592, 9570149208162304, 0, 11258999068426240, 0, 9007199254740992, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 151152620939976065941504, 0, 2508757194024499019776, 2656331146614175432704, 0, 0, 2361183241434822606848, 0, 0, 0, 0, 226673591177742970257408, 151115727451828646838272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046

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
    ((certificate.witnesses.toList.drop 46).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 46).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness046

def originalWitnessWindow046To047 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[17, 19, 24, 29, 33, 35], [1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 46, 48, 49, 50, 51, 52, 54, 59, 61, 63, 65, 67, 68, 71, 76, 77, 79], #[0, 2, 8648951978132566030, 8, 16, 4503599627370528, 0, 128, 0, 0, 0, 0, 4096, 151115727451828646846464, 8646911284551413760, 604462909807314587385856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 4785074604081152, 8648951978132504576, 19140298416324608, 2251799813685248, 4503599627370496, 0, 18014398509481984, 0, 0, 0, 0, 8646911284551352320, 0, 8646911284551352320, 0, 9223372036854775808, 0, 151152620939976065941504, 0, 147573952589676412928, 2656331146614175432704, 0, 0, 2361183241434822606848, 0, 0, 0, 0, 75557863725914323419136, 151115727451828646838272, 0, 604462909807314587353088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047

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
    ((certificate.witnesses.toList.drop 47).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 47).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness047

def originalWitnessWindow047To048 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[15, 19, 24, 28, 29, 34], [2, 3, 4, 6, 7, 12, 14, 15, 29, 33, 42, 45, 46, 49, 50, 51, 54, 59, 61, 63, 66, 67, 68, 70, 71, 76, 78], #[0, 0, 4, 8, 16, 0, 1180591620717411303488, 128, 0, 0, 0, 0, 4096, 0, 16384, 604467521528517655298048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680182760240486672338952, 0, 0, 0, 604615096607015829536776, 0, 0, 0, 0, 0, 0, 0, 0, 680025961719582362210304, 0, 0, 604467521528517655298048, 70368744177664, 0, 0, 2306405959167115264, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 9223372036854775808, 0, 0, 73786976294838206464, 2508757194024499019776, 295147905179352825856, 0, 1180591620717411303424, 2361183241434822606848, 0, 0, 0, 0, 377789318629571617095680, 0, 302231454903657293676544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[48]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness048
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048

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
    ((certificate.witnesses.toList.drop 48).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 48).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness048

def originalWitnessWindow048To049 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 48).take 1

theorem originalWitnessesChecked048To049 :
    (originalWitnessWindow048To049).all originalWitnessChecker = true :=
  OriginalBitwiseWitness048.archivedCoordinatePassed

#print axioms originalWitnessesChecked048To049

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[12, 14, 18, 23, 29, 30], [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 29, 32, 33, 38, 41, 42, 44, 46, 48, 49, 51, 53, 59, 60, 63, 65, 67, 68, 71, 72, 73], #[0, 2, 4, 8, 16, 0, 9007199254741056, 2361183241434822606976, 256, 9444732965739290427904, 0, 2199023257600, 4096, 1152921504606855168, 17592186060800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 17596481011712, 2207613190144, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 21990232555520, 0, 17592186044416, 0, 70368744177664, 0, 1153202979583557632, 9570149208162304, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 1729382256910270464, 1152921504606846976, 0, 0, 9223372036854775808, 0, 9481626453886709530624, 0, 2508757194024499019776, 2656331146614175432704, 0, 0, 2361183241434822606848, 14167099448608935641088, 9444732965739290427392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[49]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness049
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049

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
    ((certificate.witnesses.toList.drop 49).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 49).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness049

def originalWitnessWindow049To050 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 49).take 1

theorem originalWitnessesChecked049To050 :
    (originalWitnessWindow049To050).all originalWitnessChecker = true :=
  OriginalBitwiseWitness049.archivedCoordinatePassed

#print axioms originalWitnessesChecked049To050

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[11, 15, 17, 24, 29, 30], [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 15, 29, 32, 33, 38, 40, 42, 45, 46, 48, 49, 51, 52, 59, 61, 63, 65, 67, 68, 71, 72, 73], #[0, 2, 4, 8, 16, 4503599627370528, 0, 2361183241434822606976, 256, 9444732965739290427904, 1099511628800, 0, 4096, 0, 2305843009213710336, 35184372121600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 1103806595072, 35192962023424, 0, 0, 0, 0, 1374389534720, 0, 1099511627776, 0, 39582418599936, 0, 0, 35184372088832, 70368744177664, 0, 4785074604081152, 2306405959167115264, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 9223372036854775808, 0, 9481626453886709530624, 0, 2508757194024499019776, 2656331146614175432704, 0, 0, 2361183241434822606848, 14167099448608935641088, 9444732965739290427392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[50]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness050
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050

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
    ((certificate.witnesses.toList.drop 50).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 50).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness050

def originalWitnessWindow050To051 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 50).take 1

theorem originalWitnessesChecked050To051 :
    (originalWitnessWindow050To051).all originalWitnessChecker = true :=
  OriginalBitwiseWitness050.archivedCoordinatePassed

#print axioms originalWitnessesChecked050To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[15, 17, 19, 24, 29, 33], [1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 29, 33, 42, 45, 46, 48, 49, 50, 51, 52, 54, 59, 61, 63, 65, 67, 68, 71, 76, 77], #[0, 2, 8648951978132566030, 8, 16, 4503599627370528, 0, 128, 0, 0, 0, 0, 4096, 151115727451828646846464, 8646911284551413760, 604467521528517655298048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680182760240486672338952, 0, 0, 0, 604615096607015829536776, 0, 0, 0, 0, 0, 0, 0, 0, 680025961719582362210304, 0, 0, 604467521528517655298048, 70368744177664, 0, 4785074604081152, 8648951978132504576, 19140298416324608, 2251799813685248, 4503599627370496, 0, 18014398509481984, 0, 0, 0, 0, 8646911284551352320, 0, 8646911284551352320, 0, 9223372036854775808, 0, 151152620939976065941504, 0, 2508757194024499019776, 2656331146614175432704, 0, 0, 2361183241434822606848, 0, 0, 0, 0, 226673591177742970257408, 151115727451828646838272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[51]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness051
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051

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
    ((certificate.witnesses.toList.drop 51).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 51).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness051

def originalWitnessWindow051To052 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 51).take 1

theorem originalWitnessesChecked051To052 :
    (originalWitnessWindow051To052).all originalWitnessChecker = true :=
  OriginalBitwiseWitness051.archivedCoordinatePassed

#print axioms originalWitnessesChecked051To052

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[12, 14, 19, 23, 28, 30], [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 29, 32, 33, 38, 41, 42, 44, 46, 48, 50, 51, 54, 59, 60, 63, 65, 66, 68, 70, 72, 73], #[0, 2, 4, 8, 16, 0, 1180591620717411303488, 18014398509482112, 256, 9444732965739290427904, 0, 2199023257600, 4096, 1152921504606855168, 17592186060800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 17596481011712, 2207613190144, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 21990232555520, 0, 17592186044416, 0, 70368744177664, 0, 1153202979583557632, 0, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 1729382256910270464, 1152921504606846976, 0, 0, 9223372036854775808, 0, 9481626453886709530624, 1254378597012249509888, 0, 1475739525896764129280, 0, 1180591620717411303424, 0, 14167099448608935641088, 9444732965739290427392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[52]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness052
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052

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
    ((certificate.witnesses.toList.drop 52).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 52).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness052

def originalWitnessWindow052To053 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 52).take 1

theorem originalWitnessesChecked052To053 :
    (originalWitnessWindow052To053).all originalWitnessChecker = true :=
  OriginalBitwiseWitness052.archivedCoordinatePassed

#print axioms originalWitnessesChecked052To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 98 42 := ⟨[12, 13, 19, 21, 27, 34], [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 29, 31, 33, 38, 41, 42, 43, 46, 49, 50, 51, 54, 55, 57, 63, 65, 66, 68, 69, 76, 78], #[0, 2, 4, 8, 16, 590295810358705651744, 0, 18014398509482112, 256, 0, 144115188075856896, 2199023257600, 4096, 8796093030400, 302231454903657293692928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 8798240505856, 0, 2207613190144, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 13194139533312, 8796093022208, 0, 0, 70368744177664, 0, 0, 144678138029277184, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 9223372036854775808, 0, 627189298506124754944, 302305241879952131883008, 0, 885443715538058477568, 590295810358705651712, 0, 0, 0, 0, 0, 0, 377789318629571617095680, 0, 302231454903657293676544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[53]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 98) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 98).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness053
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053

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
    ((certificate.witnesses.toList.drop 53).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 53).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness053

def originalWitnessWindow053To054 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 53).take 1

theorem originalWitnessesChecked053To054 :
    (originalWitnessWindow053To054).all originalWitnessChecker = true :=
  OriginalBitwiseWitness053.archivedCoordinatePassed

#print axioms originalWitnessesChecked053To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow054To078 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 54).take 24

theorem originalWitnessesChecked054To078 :
    (originalWitnessWindow054To078).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked054To078

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow078To102 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 78).take 24

theorem originalWitnessesChecked078To102 :
    (originalWitnessWindow078To102).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked078To102

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow102To126 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 102).take 24

theorem originalWitnessesChecked102To126 :
    (originalWitnessWindow102To126).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked102To126

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow126To150 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 126).take 24

theorem originalWitnessesChecked126To150 :
    (originalWitnessWindow126To150).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked126To150

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow150To174 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 150).take 24

theorem originalWitnessesChecked150To174 :
    (originalWitnessWindow150To174).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked150To174

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow174To198 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 174).take 24

theorem originalWitnessesChecked174To198 :
    (originalWitnessWindow174To198).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked174To198

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow198To222 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 198).take 24

theorem originalWitnessesChecked198To222 :
    (originalWitnessWindow198To222).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked198To222

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow222To246 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 222).take 24

theorem originalWitnessesChecked222To246 :
    (originalWitnessWindow222To246).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked222To246

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow246To270 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 246).take 24

theorem originalWitnessesChecked246To270 :
    (originalWitnessWindow246To270).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked246To270

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow270To294 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 270).take 24

theorem originalWitnessesChecked270To294 :
    (originalWitnessWindow270To294).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked270To294

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow294To318 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 294).take 24

theorem originalWitnessesChecked294To318 :
    (originalWitnessWindow294To318).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked294To318

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow318To342 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 318).take 24

theorem originalWitnessesChecked318To342 :
    (originalWitnessWindow318To342).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked318To342

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow342To366 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 342).take 24

theorem originalWitnessesChecked342To366 :
    (originalWitnessWindow342To366).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked342To366

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow366To390 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 366).take 24

theorem originalWitnessesChecked366To390 :
    (originalWitnessWindow366To390).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked366To390

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow390To414 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 390).take 24

theorem originalWitnessesChecked390To414 :
    (originalWitnessWindow390To414).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked390To414

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow414To438 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 414).take 24

theorem originalWitnessesChecked414To438 :
    (originalWitnessWindow414To438).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked414To438

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow438To462 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 438).take 24

theorem originalWitnessesChecked438To462 :
    (originalWitnessWindow438To462).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked438To462

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow462To486 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 462).take 24

theorem originalWitnessesChecked462To486 :
    (originalWitnessWindow462To486).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked462To486

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow486To510 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 486).take 24

theorem originalWitnessesChecked486To510 :
    (originalWitnessWindow486To510).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked486To510

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow510To534 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 510).take 24

theorem originalWitnessesChecked510To534 :
    (originalWitnessWindow510To534).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked510To534

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow534To558 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 534).take 24

theorem originalWitnessesChecked534To558 :
    (originalWitnessWindow534To558).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked534To558

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow558To567 :
    List (BaseCocycleCoordinateWitness 13 98 42) :=
  (certificate.witnesses.toList.drop 558).take 9

theorem originalWitnessesChecked558To567 :
    (originalWitnessWindow558To567).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked558To567

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207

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
      originalWitnessWindow037To038 ++
      originalWitnessWindow038To039 ++
      originalWitnessWindow039To040 ++
      originalWitnessWindow040To041 ++
      originalWitnessWindow041To042 ++
      originalWitnessWindow042To043 ++
      originalWitnessWindow043To044 ++
      originalWitnessWindow044To045 ++
      originalWitnessWindow045To046 ++
      originalWitnessWindow046To047 ++
      originalWitnessWindow047To048 ++
      originalWitnessWindow048To049 ++
      originalWitnessWindow049To050 ++
      originalWitnessWindow050To051 ++
      originalWitnessWindow051To052 ++
      originalWitnessWindow052To053 ++
      originalWitnessWindow053To054 ++
      originalWitnessWindow054To078 ++
      originalWitnessWindow078To102 ++
      originalWitnessWindow102To126 ++
      originalWitnessWindow126To150 ++
      originalWitnessWindow150To174 ++
      originalWitnessWindow174To198 ++
      originalWitnessWindow198To222 ++
      originalWitnessWindow222To246 ++
      originalWitnessWindow246To270 ++
      originalWitnessWindow270To294 ++
      originalWitnessWindow294To318 ++
      originalWitnessWindow318To342 ++
      originalWitnessWindow342To366 ++
      originalWitnessWindow366To390 ++
      originalWitnessWindow390To414 ++
      originalWitnessWindow414To438 ++
      originalWitnessWindow438To462 ++
      originalWitnessWindow462To486 ++
      originalWitnessWindow486To510 ++
      originalWitnessWindow510To534 ++
      originalWitnessWindow534To558 ++
      originalWitnessWindow558To567 := by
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
      originalWitnessesChecked037To038,
      originalWitnessesChecked038To039,
      originalWitnessesChecked039To040,
      originalWitnessesChecked040To041,
      originalWitnessesChecked041To042,
      originalWitnessesChecked042To043,
      originalWitnessesChecked043To044,
      originalWitnessesChecked044To045,
      originalWitnessesChecked045To046,
      originalWitnessesChecked046To047,
      originalWitnessesChecked047To048,
      originalWitnessesChecked048To049,
      originalWitnessesChecked049To050,
      originalWitnessesChecked050To051,
      originalWitnessesChecked051To052,
      originalWitnessesChecked052To053,
      originalWitnessesChecked053To054,
      originalWitnessesChecked054To078,
      originalWitnessesChecked078To102,
      originalWitnessesChecked102To126,
      originalWitnessesChecked126To150,
      originalWitnessesChecked150To174,
      originalWitnessesChecked174To198,
      originalWitnessesChecked198To222,
      originalWitnessesChecked222To246,
      originalWitnessesChecked246To270,
      originalWitnessesChecked270To294,
      originalWitnessesChecked294To318,
      originalWitnessesChecked318To342,
      originalWitnessesChecked342To366,
      originalWitnessesChecked366To390,
      originalWitnessesChecked390To414,
      originalWitnessesChecked414To438,
      originalWitnessesChecked438To462,
      originalWitnessesChecked462To486,
      originalWitnessesChecked486To510,
      originalWitnessesChecked510To534,
      originalWitnessesChecked534To558,
      originalWitnessesChecked558To567, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 42
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207
