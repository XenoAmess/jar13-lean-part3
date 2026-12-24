module

public import R865MarkedCore203Part008
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial203MaskPermissionsTreeWindow015
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore203Part009
public import R865MarkedCore203Part010
public import R865MarkedCore203Part011

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness092
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[14, 18, 19, 21, 22, 27], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 47, 48, 49, 50, 51, 54, 59, 60, 61, 63, 64, 65, 67, 68, 69, 75, 76], #[1, 2, 35888059530608767, 8, 295147905179352825872, 590295810358705651744, 33776997205278840, 0, 0, 0, 0, 2048, 4096, 2305843009213702144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 1153202979583557632, 2306405959167115264, 35888059530608640, 33776997205278720, 0, 0, 33776997205278720, 0, 0, 0, 0, 576460752303423488, 1152921504606846976, 2305843009213693952, 0, 9223372036854775808, 18446744073709551616, 627189298506124754944, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 0, 0, 0, 0, 113336795588871485128704, 75557863725914323419136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[92]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness092
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness092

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
    ((certificate.witnesses.toList.drop 92).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 92).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness092

def originalWitnessWindow092To093 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 92).take 1

theorem originalWitnessesChecked092To093 :
    (originalWitnessWindow092To093).all originalWitnessChecker = true :=
  OriginalBitwiseWitness092.archivedCoordinatePassed

#print axioms originalWitnessesChecked092To093

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness093
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[12, 19, 22, 27], [0, 1, 3, 4, 5, 11, 12, 13, 47, 48, 49, 51, 52, 59, 61, 63, 64, 65, 67, 69, 75, 76], #[1, 2, 0, 8, 4503599627370512, 590295810358705651744, 0, 0, 0, 0, 0, 2048, 75557863725914323423232, 2305843009213702144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 4785074604081152, 2306405959167115264, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 9223372036854775808, 75576310469988032970752, 627189298506124754944, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 113336795588871485128704, 75557863725914323419136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[93]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness093
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness093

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
    ((certificate.witnesses.toList.drop 93).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 93).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness093

def originalWitnessWindow093To094 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 93).take 1

theorem originalWitnessesChecked093To094 :
    (originalWitnessWindow093To094).all originalWitnessChecker = true :=
  OriginalBitwiseWitness093.archivedCoordinatePassed

#print axioms originalWitnessesChecked093To094

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness094
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[6, 10, 22, 24], [0, 1, 3, 4, 5, 7, 8, 9, 31, 32, 33, 35, 36, 39, 41, 63, 64, 65, 67, 69, 71, 72], #[1, 2, 0, 8, 68719476752, 590295810358705651744, 0, 128, 4722366482869645213952, 2199023256064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 73014444032, 2207613190144, 0, 103079215104, 68719476736, 0, 0, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 4740813226943354765312, 627189298506124754944, 0, 737869762948382064640, 0, 590295810358705651712, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[94]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness094
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness094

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
    ((certificate.witnesses.toList.drop 94).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 94).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness094

def originalWitnessWindow094To095 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 94).take 1

theorem originalWitnessesChecked094To095 :
    (originalWitnessWindow094To095).all originalWitnessChecker = true :=
  OriginalBitwiseWitness094.archivedCoordinatePassed

#print axioms originalWitnessesChecked094To095

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness095
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[2, 4, 6, 26, 27, 34], [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 19, 22, 23, 25, 31, 32, 33, 35, 36, 43, 45, 63, 64, 66, 71, 74, 75, 76, 79, 81, 83, 85, 95, 97, 99, 101], #[1, 2, 4, 8, 68719476752, 0, 4194368, 128, 0, 33554944, 18889465931478580855808, 2048, 75557863725914323423232, 2535339886082686506311369105408, 0, 32768, 0, 33685504, 4456448, 4718592, 0, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 2147483648, 73014444032, 2693757525484987513373456334848, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 3169126500570573547722223124480, 0, 2535301200456458838177778499584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 75576310469988032970752, 0, 18963252907773419061248, 0, 0, 0, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 113336795588871485128704, 75557863725914323419136, 0, 0, 3367248286203568013456745441282, 0, 2693798628962854410765396353026, 0, 3169174857603358132889211381760, 0, 2535339886082686506311369105408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3367196906856234391716820418560, 0, 2693757525484987513373456334848, 0, 3169126500570573547722223124480, 0, 2535301200456458838177778499584, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[95]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness095
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness095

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
    ((certificate.witnesses.toList.drop 95).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 95).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness095

def originalWitnessWindow095To096 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 95).take 1

theorem originalWitnessesChecked095To096 :
    (originalWitnessWindow095To096).all originalWitnessChecker = true :=
  OriginalBitwiseWitness095.archivedCoordinatePassed

#print axioms originalWitnessesChecked095To096

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness096
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[4, 11, 15, 19, 32, 33], [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 23, 25, 27, 30, 31, 32, 34, 39, 42, 43, 44, 47, 48, 49, 55, 56, 59, 61, 79, 80, 82, 83, 84, 86, 87, 90, 91, 94, 95, 96, 99, 100], #[1, 2, 4, 0, 0, 0, 0, 128, 72057594037928192, 33554944, 4398046512128, 2048, 1267669943041343253155684552704, 2305843009213702144, 19884411881021420666640941056, 32768, 0, 33685504, 21044980667851464674359115776, 0, 0, 0, 0, 41943040, 0, 33554432, 0, 22282920707136844949392195584, 0, 0, 19807040628566084399459729408, 2147483648, 1346878762742493756686728167424, 0, 4415226380288, 0, 0, 0, 0, 4947802324992, 0, 0, 4398046511104, 1901475900342344128633333874688, 1267650600228229419088889249792, 0, 0, 140737488355328, 72339069014638592, 2306405959167115264, 0, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10275869466724347985004544, 1346899314481427205378403209216, 0, 21127187623585259458238889984, 9671406556917033397651456, 1267669943041343253155684552704, 0, 19884411881021420666640941056, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 22282920707136844949392195584, 0, 0, 19807040628566084399459729408, 2020318144113740635023649800192, 1346878762742493756682433200128, 0, 0, 1901475900342344128633333874688, 1267650600228229419088889249792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[96]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness096
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness096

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
    ((certificate.witnesses.toList.drop 96).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 96).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness096

def originalWitnessWindow096To097 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 96).take 1

theorem originalWitnessesChecked096To097 :
    (originalWitnessWindow096To097).all originalWitnessChecker = true :=
  OriginalBitwiseWitness096.archivedCoordinatePassed

#print axioms originalWitnessesChecked096To097

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness097
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[4, 8, 13, 17, 32, 34], [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 23, 25, 27, 30, 31, 33, 34, 35, 38, 43, 45, 47, 49, 50, 51, 53, 55, 58, 79, 81, 82, 83, 85, 86, 87, 90, 91, 94, 95, 97, 99, 101], #[0, 2, 4, 8, 0, 9007199254741024, 274877907008, 128, 0, 33554944, 288230376151712768, 10275869466724347985004544, 0, 2693798628962854410756806418432, 21127187623585259458238889984, 32768, 0, 33685504, 21044980667851464674359115776, 0, 0, 0, 0, 41943040, 0, 33554432, 0, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 2147483648, 0, 2693757525484987513373456334848, 292057776128, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 3367196906856234391706083000320, 0, 2693757525484987513364866400256, 0, 140737488355328, 0, 9570149208162304, 289356276058554368, 11258999068426240, 0, 9007199254740992, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10275869466724347985004544, 0, 2693798628962854410756806418432, 21127187623585259458238889984, 10275869466724347985004544, 0, 2693798628962854410756806418432, 21127187623585259458238889984, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 3367196906856234391706083000320, 0, 2693757525484987513364866400256, 0, 3367196906856234391706083000320, 0, 2693757525484987513364866400256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[97]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness097
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness097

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
    ((certificate.witnesses.toList.drop 97).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 97).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness097

def originalWitnessWindow097To098 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 97).take 1

theorem originalWitnessesChecked097To098 :
    (originalWitnessWindow097To098).all originalWitnessChecker = true :=
  OriginalBitwiseWitness097.archivedCoordinatePassed

#print axioms originalWitnessesChecked097To098

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness098
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[3, 8, 13, 17, 32, 33, 34], [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 23, 24, 27, 30, 31, 32, 33, 34, 35, 38, 43, 44, 45, 47, 49, 50, 51, 53, 55, 58, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 94, 95, 96, 97, 99, 100, 101], #[1, 2, 4, 8, 0, 9007199254741024, 274877907008, 128, 16777472, 0, 288230376151712768, 10275869466724347985004544, 1346899314481427205378403209216, 2693798628962854410756806418432, 21127187623585259458238889984, 32768, 16842752, 0, 21044980667851464674359115776, 0, 0, 0, 0, 25165824, 16777216, 0, 0, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 2147483648, 1346878762742493756686728167424, 2693757525484987513373456334848, 292057776128, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 673439381371246878341216600064, 1346878762742493756682433200128, 2693757525484987513364866400256, 0, 140737488355328, 0, 9570149208162304, 289356276058554368, 11258999068426240, 0, 9007199254740992, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10275869466724347985004544, 1346899314481427205378403209216, 2693798628962854410756806418432, 21127187623585259458238889984, 10275869466724347985004544, 1346899314481427205378403209216, 2693798628962854410756806418432, 21127187623585259458238889984, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 673439381371246878341216600064, 1346878762742493756682433200128, 2693757525484987513364866400256, 0, 673439381371246878341216600064, 1346878762742493756682433200128, 2693757525484987513364866400256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[98]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness098
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness098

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
    ((certificate.witnesses.toList.drop 98).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 98).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness098

def originalWitnessWindow098To099 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 98).take 1

theorem originalWitnessesChecked098To099 :
    (originalWitnessWindow098To099).all originalWitnessChecker = true :=
  OriginalBitwiseWitness098.archivedCoordinatePassed

#print axioms originalWitnessesChecked098To099

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness099
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[7, 21, 28, 33], [0, 1, 3, 4, 5, 11, 12, 13, 31, 32, 33, 35, 37, 43, 44, 63, 64, 65, 67, 68, 75, 77, 79, 80, 83, 84, 95, 96, 99, 100], #[1, 2, 0, 8, 295147905179352825872, 137438953504, 0, 0, 0, 0, 0, 2048, 1267669943041343253155684552704, 151115727451828646846464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 1346878762742493756686728167424, 146028888064, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 1901475900342344128633333874688, 1267650600228229419088889249792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 313594649253062377472, 151152620939976065941504, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 188894659314785808547840, 0, 151115727451828646838272, 0, 2020348971722140808074047264769, 1346899314481427205382698176513, 0, 0, 1901504914562014879733526829056, 1267669943041343253155684552704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2020318144113740635030092251136, 1346878762742493756686728167424, 0, 0, 1901475900342344128633333874688, 1267650600228229419088889249792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[99]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness099
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness099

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
    ((certificate.witnesses.toList.drop 99).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 99).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness099

def originalWitnessWindow099To100 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 99).take 1

theorem originalWitnessesChecked099To100 :
    (originalWitnessWindow099To100).all originalWitnessChecker = true :=
  OriginalBitwiseWitness099.archivedCoordinatePassed

#print axioms originalWitnessesChecked099To100

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness100
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[2, 21, 29, 30], [0, 2, 3, 4, 6, 11, 12, 14, 15, 16, 18, 19, 22, 27, 28, 63, 64, 66, 67, 68, 75, 78, 79, 80, 83, 84, 87, 88, 91, 92], #[1, 0, 4, 8, 295147905179352825872, 0, 4194368, 0, 0, 0, 0, 2048, 4971102970255355166660235264, 0, 302231454903657293692928, 32768, 5261245166962866168589778944, 0, 4456448, 4718592, 0, 0, 4194304, 0, 0, 0, 0, 7427640235712281649797398528, 4951760157141521099864932352, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 313594649253062377472, 0, 302305241879952131883008, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 340010386766614455386112, 0, 0, 302231454903657293676544, 7922695358844472296839682049, 5281796905896314864559788033, 0, 0, 7456654455383032749990352896, 4971102970255355166660235264, 0, 0, 7891867750444299252884668416, 5261245166962866168589778944, 0, 0, 7427640235712281649797398528, 4951760157141521099864932352, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[100]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness100
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness100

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
    ((certificate.witnesses.toList.drop 100).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 100).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness100

def originalWitnessWindow100To101 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 100).take 1

theorem originalWitnessesChecked100To101 :
    (originalWitnessWindow100To101).all originalWitnessChecker = true :=
  OriginalBitwiseWitness100.archivedCoordinatePassed

#print axioms originalWitnessesChecked100To101

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness101
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[3, 8, 10, 22, 27, 32], [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 23, 24, 27, 30, 31, 33, 34, 35, 38, 39, 41, 63, 64, 65, 67, 69, 75, 76, 79, 82, 83, 86, 87, 90, 91, 94], #[1, 2, 4, 8, 0, 590295810358705651744, 274877907008, 128, 16777472, 2199023256064, 0, 2048, 75557863725914323423232, 0, 19884411881021420666640941056, 32768, 16842752, 0, 21044980667851464674359115776, 0, 0, 0, 0, 25165824, 16777216, 0, 0, 22282920707136844949392195584, 0, 0, 19807040628566084399459729408, 2147483648, 0, 2207613190144, 292057776128, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 75576310469988032970752, 627189298506124754944, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 113336795588871485128704, 75557863725914323419136, 0, 0, 23768086076533416890519046148, 0, 0, 21127187623585259458239152132, 22369963366149098249971058688, 0, 0, 19884411881021420666640941056, 23675603251332897758654005248, 0, 0, 21044980667851464674359115776, 22282920707136844949392195584, 0, 0, 19807040628566084399459729408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[101]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness101
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness101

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
    ((certificate.witnesses.toList.drop 101).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 101).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness101

def originalWitnessWindow101To102 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 101).take 1

theorem originalWitnessesChecked101To102 :
    (originalWitnessWindow101To102).all originalWitnessChecker = true :=
  OriginalBitwiseWitness101.archivedCoordinatePassed

#print axioms originalWitnessesChecked101To102

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness102
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[3, 11, 32, 33], [0, 2, 7, 8, 10, 11, 12, 14, 15, 16, 18, 23, 24, 27, 30, 31, 32, 34, 39, 42, 43, 44, 79, 80, 82, 83, 84, 86, 87, 90, 91, 94, 95, 96, 99, 100], #[1, 0, 4, 0, 0, 0, 0, 128, 16777472, 0, 4398046512128, 10275869466724347985004544, 1346899314481427205378403209216, 0, 21127187623585259458238889984, 32768, 16842752, 0, 21044980667851464674359115776, 0, 0, 0, 0, 25165824, 16777216, 0, 0, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 2147483648, 1346878762742493756686728167424, 0, 4415226380288, 0, 0, 0, 0, 4947802324992, 0, 0, 4398046511104, 2020318144113740635023649800192, 1346878762742493756682433200128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10275869466724347985004544, 1346899314481427205378403209216, 0, 21127187623585259458238889984, 10275869466724347985004544, 1346899314481427205378403209216, 0, 21127187623585259458238889984, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 2020318144113740635023649800192, 1346878762742493756682433200128, 0, 0, 2020318144113740635023649800192, 1346878762742493756682433200128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[102]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness102
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness102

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
    ((certificate.witnesses.toList.drop 102).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 102).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness102

def originalWitnessWindow102To103 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 102).take 1

theorem originalWitnessesChecked102To103 :
    (originalWitnessWindow102To103).all originalWitnessChecker = true :=
  OriginalBitwiseWitness102.archivedCoordinatePassed

#print axioms originalWitnessesChecked102To103

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness103
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[3, 8, 22, 26, 32, 33, 34], [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 23, 24, 27, 30, 31, 32, 33, 34, 35, 38, 43, 44, 45, 63, 65, 66, 67, 69, 71, 74, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 94, 95, 96, 97, 99, 100, 101], #[1, 2, 4, 8, 0, 590295810358705651744, 274877907008, 128, 16777472, 0, 18889465931478580855808, 10275869466724347985004544, 1346899314481427205378403209216, 2693798628962854410756806418432, 21127187623585259458238889984, 32768, 16842752, 0, 21044980667851464674359115776, 0, 0, 0, 0, 25165824, 16777216, 0, 0, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 2147483648, 1346878762742493756686728167424, 2693757525484987513373456334848, 292057776128, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 673439381371246878341216600064, 1346878762742493756682433200128, 2693757525484987513364866400256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 627189298506124754944, 18963252907773419061248, 737869762948382064640, 0, 590295810358705651712, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 0, 0, 0, 0, 10275869466724347985004544, 1346899314481427205378403209216, 2693798628962854410756806418432, 21127187623585259458238889984, 10275869466724347985004544, 1346899314481427205378403209216, 2693798628962854410756806418432, 21127187623585259458238889984, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 23675603251332897758653710336, 0, 0, 21044980667851464674358853632, 673439381371246878341216600064, 1346878762742493756682433200128, 2693757525484987513364866400256, 0, 673439381371246878341216600064, 1346878762742493756682433200128, 2693757525484987513364866400256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[103]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness103
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness103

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
    ((certificate.witnesses.toList.drop 103).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 103).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness103

def originalWitnessWindow103To104 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 103).take 1

theorem originalWitnessesChecked103To104 :
    (originalWitnessWindow103To104).all originalWitnessChecker = true :=
  OriginalBitwiseWitness103.archivedCoordinatePassed

#print axioms originalWitnessesChecked103To104

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness104
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[4, 8, 22, 24, 26, 30, 34], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 23, 25, 27, 28, 31, 33, 34, 35, 38, 43, 45, 63, 64, 65, 66, 67, 69, 71, 72, 74, 79, 80, 81, 83, 84, 85, 87, 88, 91, 92, 95, 97, 99, 101], #[1, 2, 4, 8, 0, 590295810358705651744, 274877907008, 128, 4722366482869645213952, 33554944, 18889465931478580855808, 10275869466724347985004544, 5281796905896314864559722496, 2693798628962854410756806418432, 0, 32768, 5261245166962866168589778944, 33685504, 0, 0, 0, 0, 0, 41943040, 0, 33554432, 0, 7891867750444299252884570112, 5261245166962866168589713408, 0, 0, 2147483648, 0, 2693757525484987513373456334848, 292057776128, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 3367196906856234391706083000320, 0, 2693757525484987513364866400256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 4740813226943354765312, 627189298506124754944, 18963252907773419061248, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 4722366482869645213696, 0, 18889465931478580854784, 0, 0, 0, 0, 10275869466724347985004544, 5281796905896314864559722496, 2693798628962854410756806418432, 0, 10275869466724347985004544, 5281796905896314864559722496, 2693798628962854410756806418432, 0, 7891867750444299252884570112, 5261245166962866168589713408, 0, 0, 7891867750444299252884570112, 5261245166962866168589713408, 0, 0, 3367196906856234391706083000320, 0, 2693757525484987513364866400256, 0, 3367196906856234391706083000320, 0, 2693757525484987513364866400256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[104]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness104
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness104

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
    ((certificate.witnesses.toList.drop 104).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 104).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness104

def originalWitnessWindow104To105 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 104).take 1

theorem originalWitnessesChecked104To105 :
    (originalWitnessWindow104To105).all originalWitnessChecker = true :=
  OriginalBitwiseWitness104.archivedCoordinatePassed

#print axioms originalWitnessesChecked104To105

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness105
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[2, 8, 22, 31, 34, 35], [1, 2, 3, 5, 6, 11, 13, 14, 15, 17, 18, 19, 22, 27, 29, 31, 33, 34, 35, 38, 43, 45, 46, 63, 65, 67, 69, 79, 81, 82, 83, 85, 86, 87, 89, 91, 93, 95, 97, 98, 99, 101, 102], #[0, 2, 4, 8, 0, 590304817695401443360, 64, 0, 0, 0, 0, 10275869466724347985004544, 0, 41103477866897391940018176, 5387597257925708821513612836864, 32768, 0, 10522490333925732337179557888, 4456448, 4718592, 0, 0, 4194304, 0, 0, 0, 0, 13153112917407165421474283520, 0, 10522490333925732337179426816, 0, 2147483648, 0, 2693757525484987513373456334848, 17179869184, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 673439381371246878341216600064, 0, 2693757525484987513364866400256, 5387515050969975026729732800512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 783998586001705041962, 0, 627198868801364033570, 0, 737881022119251804200, 0, 590304817695401443360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10275869466724347985004544, 0, 41103477866897391940018176, 5387597257925708821513612836864, 10275869466724347985004544, 0, 41103477866897391940018176, 5387597257925708821513612836864, 13153112917407165421474283520, 0, 10522490333925732337179426816, 0, 13153112917407165421474283520, 0, 10522490333925732337179426816, 0, 673439381371246878341216600064, 0, 2693757525484987513364866400256, 5387515050969975026729732800512, 673439381371246878341216600064, 0, 2693757525484987513364866400256, 5387515050969975026729732800512, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[105]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness105
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness105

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
    ((certificate.witnesses.toList.drop 105).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 105).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness105

def originalWitnessWindow105To106 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 105).take 1

theorem originalWitnessesChecked105To106 :
    (originalWitnessWindow105To106).all originalWitnessChecker = true :=
  OriginalBitwiseWitness105.archivedCoordinatePassed

#print axioms originalWitnessesChecked105To106

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness106
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[2, 6, 30, 35], [0, 2, 3, 4, 6, 11, 12, 14, 15, 16, 18, 19, 22, 27, 28, 31, 32, 34, 35, 36, 43, 46, 79, 80, 82, 83, 84, 86, 87, 88, 91, 92, 95, 98, 99, 102], #[1, 0, 4, 8, 68719476752, 0, 4194368, 0, 0, 0, 0, 10275869466724347985004544, 5281796905896314864559722496, 0, 5387597257925708821513612836864, 32768, 5261245166962866168589778944, 0, 4456448, 4718592, 0, 0, 4194304, 0, 0, 0, 0, 7891867750444299252884570112, 5261245166962866168589713408, 0, 0, 2147483648, 73014444032, 0, 5387515050969975026746912669696, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 6060954432341221905070949400576, 0, 0, 5387515050969975026729732800512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10275869466724347985004544, 5281796905896314864559722496, 0, 5387597257925708821513612836864, 10275869466724347985004544, 5281796905896314864559722496, 0, 5387597257925708821513612836864, 7891867750444299252884570112, 5261245166962866168589713408, 0, 0, 7891867750444299252884570112, 5261245166962866168589713408, 0, 0, 6060954432341221905070949400576, 0, 0, 5387515050969975026729732800512, 6060954432341221905070949400576, 0, 0, 5387515050969975026729732800512, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[106]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness106
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness106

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
    ((certificate.witnesses.toList.drop 106).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 106).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness106

def originalWitnessWindow106To107 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 106).take 1

theorem originalWitnessesChecked106To107 :
    (originalWitnessWindow106To107).all originalWitnessChecker = true :=
  OriginalBitwiseWitness106.archivedCoordinatePassed

#print axioms originalWitnessesChecked106To107

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness107
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[3, 25, 27, 31], [0, 1, 7, 8, 9, 11, 12, 13, 15, 16, 17, 23, 24, 27, 29, 63, 64, 65, 71, 73, 75, 76, 79, 81, 83, 85, 87, 89, 91, 93], #[1, 2, 0, 0, 0, 0, 0, 128, 16777472, 9444732965739290427904, 0, 2048, 75557863725914323423232, 9942205940510710333320470528, 0, 32768, 16842752, 10522490333925732337179557888, 0, 0, 0, 0, 0, 25165824, 16777216, 0, 0, 12379400392853802749662330880, 0, 9903520314283042199729864704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 75576310469988032970752, 9481626453886709530624, 0, 0, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 113336795588871485128704, 75557863725914323419136, 0, 0, 13204492264740787161399470082, 0, 10563593811792629729119576066, 0, 12427757425638387916650588160, 0, 9942205940510710333320470528, 0, 13153112917407165421474447360, 0, 10522490333925732337179557888, 0, 12379400392853802749662330880, 0, 9903520314283042199729864704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[107]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness107
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness107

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
    ((certificate.witnesses.toList.drop 107).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 107).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness107

def originalWitnessWindow107To108 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 107).take 1

theorem originalWitnessesChecked107To108 :
    (originalWitnessWindow107To108).all originalWitnessChecker = true :=
  OriginalBitwiseWitness107.archivedCoordinatePassed

#print axioms originalWitnessesChecked107To108

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness108
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 40 := ⟨[3, 25, 26, 29, 31, 32], [0, 1, 2, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 23, 24, 27, 29, 30, 63, 65, 66, 71, 73, 74, 75, 78, 79, 81, 82, 83, 85, 86, 87, 89, 90, 91, 93, 94], #[126322567, 2, 4, 0, 0, 0, 0, 128, 125831040, 9444732965739290427904, 18889465931478580855808, 2048, 0, 9942205940510710333320470528, 16384, 32768, 126320640, 10522490333925732337179557888, 21044980667851464674359115776, 0, 0, 0, 0, 125829120, 125829120, 0, 0, 2475880078570760549932466176, 0, 9903520314283042199729864704, 19807040628566084399459729408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 9481626453886709530624, 73786976294838206464, 0, 0, 0, 0, 2361183241434822606848, 0, 9444732965739290427392, 18889465931478580854784, 340010386766614455386112, 0, 0, 302231454903657293676544, 2640898452948157432279894016, 0, 10563593811792629729119576064, 21127187623585259458239152128, 2485551485127677583330117632, 0, 9942205940510710333320470528, 19884411881021420666640941056, 2630622583481433084294889472, 0, 10522490333925732337179557888, 21044980667851464674359115776, 2475880078570760549932466176, 0, 9903520314283042199729864704, 19807040628566084399459729408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[108]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness108
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness108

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
    ((certificate.witnesses.toList.drop 108).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 108).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness108

def originalWitnessWindow108To109 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 108).take 1

theorem originalWitnessesChecked108To109 :
    (originalWitnessWindow108To109).all originalWitnessChecker = true :=
  OriginalBitwiseWitness108.archivedCoordinatePassed

#print axioms originalWitnessesChecked108To109

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow109To133 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 109).take 24

theorem originalWitnessesChecked109To133 :
    (originalWitnessWindow109To133).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked109To133

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow133To157 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 133).take 24

theorem originalWitnessesChecked133To157 :
    (originalWitnessWindow133To157).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked133To157

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow157To181 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 157).take 24

theorem originalWitnessesChecked157To181 :
    (originalWitnessWindow157To181).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked157To181

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow181To205 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 181).take 24

theorem originalWitnessesChecked181To205 :
    (originalWitnessWindow181To205).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked181To205

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow205To229 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 205).take 24

theorem originalWitnessesChecked205To229 :
    (originalWitnessWindow205To229).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked205To229

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow229To253 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 229).take 24

theorem originalWitnessesChecked229To253 :
    (originalWitnessWindow229To253).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked229To253

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow253To277 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 253).take 24

theorem originalWitnessesChecked253To277 :
    (originalWitnessWindow253To277).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked253To277

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow277To301 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 277).take 24

theorem originalWitnessesChecked277To301 :
    (originalWitnessWindow277To301).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked277To301

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow301To325 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 301).take 24

theorem originalWitnessesChecked301To325 :
    (originalWitnessWindow301To325).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked301To325

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow325To349 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 325).take 24

theorem originalWitnessesChecked325To349 :
    (originalWitnessWindow325To349).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked325To349

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow349To373 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 349).take 24

theorem originalWitnessesChecked349To373 :
    (originalWitnessWindow349To373).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked349To373

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow373To397 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 373).take 24

theorem originalWitnessesChecked373To397 :
    (originalWitnessWindow373To397).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked373To397

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow397To421 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 397).take 24

theorem originalWitnessesChecked397To421 :
    (originalWitnessWindow397To421).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked397To421

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow421To445 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 421).take 24

theorem originalWitnessesChecked421To445 :
    (originalWitnessWindow421To445).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked421To445

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow445To469 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 445).take 24

theorem originalWitnessesChecked445To469 :
    (originalWitnessWindow445To469).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked445To469

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow469To493 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 469).take 24

theorem originalWitnessesChecked469To493 :
    (originalWitnessWindow469To493).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked469To493

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow493To506 :
    List (BaseCocycleCoordinateWitness 12 111 40) :=
  (certificate.witnesses.toList.drop 493).take 13

theorem originalWitnessesChecked493To506 :
    (originalWitnessWindow493To506).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked493To506

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203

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
      originalWitnessWindow054To055 ++
      originalWitnessWindow055To056 ++
      originalWitnessWindow056To057 ++
      originalWitnessWindow057To058 ++
      originalWitnessWindow058To059 ++
      originalWitnessWindow059To060 ++
      originalWitnessWindow060To061 ++
      originalWitnessWindow061To062 ++
      originalWitnessWindow062To063 ++
      originalWitnessWindow063To064 ++
      originalWitnessWindow064To065 ++
      originalWitnessWindow065To066 ++
      originalWitnessWindow066To067 ++
      originalWitnessWindow067To068 ++
      originalWitnessWindow068To069 ++
      originalWitnessWindow069To070 ++
      originalWitnessWindow070To071 ++
      originalWitnessWindow071To072 ++
      originalWitnessWindow072To073 ++
      originalWitnessWindow073To074 ++
      originalWitnessWindow074To075 ++
      originalWitnessWindow075To076 ++
      originalWitnessWindow076To077 ++
      originalWitnessWindow077To078 ++
      originalWitnessWindow078To079 ++
      originalWitnessWindow079To080 ++
      originalWitnessWindow080To081 ++
      originalWitnessWindow081To082 ++
      originalWitnessWindow082To083 ++
      originalWitnessWindow083To084 ++
      originalWitnessWindow084To085 ++
      originalWitnessWindow085To086 ++
      originalWitnessWindow086To087 ++
      originalWitnessWindow087To088 ++
      originalWitnessWindow088To089 ++
      originalWitnessWindow089To090 ++
      originalWitnessWindow090To091 ++
      originalWitnessWindow091To092 ++
      originalWitnessWindow092To093 ++
      originalWitnessWindow093To094 ++
      originalWitnessWindow094To095 ++
      originalWitnessWindow095To096 ++
      originalWitnessWindow096To097 ++
      originalWitnessWindow097To098 ++
      originalWitnessWindow098To099 ++
      originalWitnessWindow099To100 ++
      originalWitnessWindow100To101 ++
      originalWitnessWindow101To102 ++
      originalWitnessWindow102To103 ++
      originalWitnessWindow103To104 ++
      originalWitnessWindow104To105 ++
      originalWitnessWindow105To106 ++
      originalWitnessWindow106To107 ++
      originalWitnessWindow107To108 ++
      originalWitnessWindow108To109 ++
      originalWitnessWindow109To133 ++
      originalWitnessWindow133To157 ++
      originalWitnessWindow157To181 ++
      originalWitnessWindow181To205 ++
      originalWitnessWindow205To229 ++
      originalWitnessWindow229To253 ++
      originalWitnessWindow253To277 ++
      originalWitnessWindow277To301 ++
      originalWitnessWindow301To325 ++
      originalWitnessWindow325To349 ++
      originalWitnessWindow349To373 ++
      originalWitnessWindow373To397 ++
      originalWitnessWindow397To421 ++
      originalWitnessWindow421To445 ++
      originalWitnessWindow445To469 ++
      originalWitnessWindow469To493 ++
      originalWitnessWindow493To506 := by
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
      originalWitnessesChecked054To055,
      originalWitnessesChecked055To056,
      originalWitnessesChecked056To057,
      originalWitnessesChecked057To058,
      originalWitnessesChecked058To059,
      originalWitnessesChecked059To060,
      originalWitnessesChecked060To061,
      originalWitnessesChecked061To062,
      originalWitnessesChecked062To063,
      originalWitnessesChecked063To064,
      originalWitnessesChecked064To065,
      originalWitnessesChecked065To066,
      originalWitnessesChecked066To067,
      originalWitnessesChecked067To068,
      originalWitnessesChecked068To069,
      originalWitnessesChecked069To070,
      originalWitnessesChecked070To071,
      originalWitnessesChecked071To072,
      originalWitnessesChecked072To073,
      originalWitnessesChecked073To074,
      originalWitnessesChecked074To075,
      originalWitnessesChecked075To076,
      originalWitnessesChecked076To077,
      originalWitnessesChecked077To078,
      originalWitnessesChecked078To079,
      originalWitnessesChecked079To080,
      originalWitnessesChecked080To081,
      originalWitnessesChecked081To082,
      originalWitnessesChecked082To083,
      originalWitnessesChecked083To084,
      originalWitnessesChecked084To085,
      originalWitnessesChecked085To086,
      originalWitnessesChecked086To087,
      originalWitnessesChecked087To088,
      originalWitnessesChecked088To089,
      originalWitnessesChecked089To090,
      originalWitnessesChecked090To091,
      originalWitnessesChecked091To092,
      originalWitnessesChecked092To093,
      originalWitnessesChecked093To094,
      originalWitnessesChecked094To095,
      originalWitnessesChecked095To096,
      originalWitnessesChecked096To097,
      originalWitnessesChecked097To098,
      originalWitnessesChecked098To099,
      originalWitnessesChecked099To100,
      originalWitnessesChecked100To101,
      originalWitnessesChecked101To102,
      originalWitnessesChecked102To103,
      originalWitnessesChecked103To104,
      originalWitnessesChecked104To105,
      originalWitnessesChecked105To106,
      originalWitnessesChecked106To107,
      originalWitnessesChecked107To108,
      originalWitnessesChecked108To109,
      originalWitnessesChecked109To133,
      originalWitnessesChecked133To157,
      originalWitnessesChecked157To181,
      originalWitnessesChecked181To205,
      originalWitnessesChecked205To229,
      originalWitnessesChecked229To253,
      originalWitnessesChecked253To277,
      originalWitnessesChecked277To301,
      originalWitnessesChecked301To325,
      originalWitnessesChecked325To349,
      originalWitnessesChecked349To373,
      originalWitnessesChecked373To397,
      originalWitnessesChecked397To421,
      originalWitnessesChecked421To445,
      originalWitnessesChecked445To469,
      originalWitnessesChecked469To493,
      originalWitnessesChecked493To506, Bool.and_self]

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 40
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial203
