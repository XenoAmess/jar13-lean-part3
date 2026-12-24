module

public import R865MarkedCore202Part012
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial202MaskPermissionsTreeWindow012
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore202Part013
public import R865MarkedCore202Part014
public import R865MarkedCore202Part015
public import R865MarkedCore202Part016

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness132
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[9, 16, 19, 24], [0, 1, 3, 4, 5, 11, 12, 13, 31, 32, 33, 35, 36, 43, 45, 47, 48, 49, 51, 53, 59, 60], #[1, 2, 0, 8, 68719476752, 9007199254741024, 0, 0, 0, 0, 0, 2048, 1152921504606851072, 35184372097024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 73014444032, 35192962023424, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 140737488355328, 1153202979583557632, 9570149208162304, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 1729382256910270464, 1152921504606846976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[132]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness132
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness132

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
    ((certificate.witnesses.toList.drop 132).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 132).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness132

def originalWitnessWindow132To133 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 132).take 1

theorem originalWitnessesChecked132To133 :
    (originalWitnessWindow132To133).all originalWitnessChecker = true :=
  OriginalBitwiseWitness132.archivedCoordinatePassed

#print axioms originalWitnessesChecked132To133

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness133
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[5, 6, 12, 16, 22, 26], [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 23, 26, 27, 28, 31, 32, 33, 39, 40, 43, 45, 47, 49, 50, 55, 57, 59, 62], #[1, 2, 4, 0, 0, 0, 0, 128, 1099511628032, 144115188075856384, 67109888, 2048, 268439552, 35184372097024, 4611686018427404288, 32768, 268500992, 0, 67371008, 0, 0, 0, 0, 75497472, 0, 0, 67108864, 402653184, 268435456, 0, 0, 2147483648, 1103806595072, 35192962023424, 0, 0, 0, 0, 0, 1649267441664, 1099511627776, 0, 0, 43980465111040, 0, 35184372088832, 0, 140737488355328, 0, 144678138029277184, 4612811918334230528, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 5188146770730811392, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[133]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness133
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness133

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
    ((certificate.witnesses.toList.drop 133).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 133).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness133

def originalWitnessWindow133To134 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 133).take 1

theorem originalWitnessesChecked133To134 :
    (originalWitnessWindow133To134).all originalWitnessChecker = true :=
  OriginalBitwiseWitness133.archivedCoordinatePassed

#print axioms originalWitnessesChecked133To134

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness134
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[2, 4, 10, 20, 23, 25], [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 15, 17, 18, 19, 22, 23, 25, 31, 33, 35, 37, 47, 49, 50, 51, 54, 55, 58, 59, 61], #[0, 2, 4, 8, 0, 590304817695401443360, 64, 128, 0, 33554944, 288230376151712768, 3074410433122151082, 0, 2459528346497720866, 0, 32768, 0, 33685504, 4456448, 4718592, 0, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 783998586001705041962, 0, 627198868801364033570, 0, 737881022119251804200, 0, 590304817695401443360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 2459528346497712128, 1125899906842624, 20266198323167232, 0, 0, 18014398509481984, 324259173170675712, 0, 0, 288230376151711744, 3074410433122140160, 0, 2459528346497712128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[134]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness134
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness134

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
    ((certificate.witnesses.toList.drop 134).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 134).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness134

def originalWitnessWindow134To135 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 134).take 1

theorem originalWitnessesChecked134To135 :
    (originalWitnessWindow134To135).all originalWitnessChecker = true :=
  OriginalBitwiseWitness134.archivedCoordinatePassed

#print axioms originalWitnessesChecked134To135

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness135
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[2, 7, 10, 20, 25, 26], [1, 2, 3, 5, 6, 11, 13, 14, 15, 17, 18, 19, 22, 27, 29, 31, 33, 35, 37, 47, 49, 50, 51, 54, 59, 61, 62], #[0, 2, 4, 8, 0, 590304817695401443360, 64, 0, 0, 0, 0, 2048, 0, 8192, 4611686018427404288, 32768, 0, 537001984, 4456448, 4718592, 0, 0, 4194304, 0, 0, 0, 0, 671088640, 0, 536870912, 0, 783998586001705041962, 0, 627198868801364033570, 0, 737881022119251804200, 0, 590304817695401443360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 2306405959167115264, 1125899906842624, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[135]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness135
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness135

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
    ((certificate.witnesses.toList.drop 135).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 135).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness135

def originalWitnessWindow135To136 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 135).take 1

theorem originalWitnessesChecked135To136 :
    (originalWitnessWindow135To136).all originalWitnessChecker = true :=
  OriginalBitwiseWitness135.archivedCoordinatePassed

#print axioms originalWitnessesChecked135To136

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness136
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[2, 6, 9, 17], [0, 2, 3, 4, 6, 11, 12, 14, 15, 16, 18, 19, 22, 27, 28, 31, 32, 34, 35, 36, 43, 46], #[1, 0, 4, 8, 68719476752, 0, 4194368, 0, 0, 0, 0, 2048, 268439552, 0, 70368744194048, 32768, 268500992, 0, 4456448, 4718592, 0, 0, 4194304, 0, 0, 0, 0, 402653184, 268435456, 0, 0, 2147483648, 73014444032, 0, 70385924046848, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[136]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness136
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness136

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
    ((certificate.witnesses.toList.drop 136).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 136).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness136

def originalWitnessWindow136To137 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 136).take 1

theorem originalWitnessesChecked136To137 :
    (originalWitnessWindow136To137).all originalWitnessChecker = true :=
  OriginalBitwiseWitness136.archivedCoordinatePassed

#print axioms originalWitnessesChecked136To137

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness137
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[2, 3, 9, 14], [0, 2, 3, 4, 6, 7, 8, 10, 15, 16, 18, 19, 22, 23, 24, 31, 32, 34, 35, 36, 39, 42], #[1, 0, 4, 8, 68719476752, 0, 4194368, 128, 16777472, 0, 4398046512128, 0, 0, 0, 0, 32768, 16842752, 0, 4456448, 4718592, 0, 0, 4194304, 25165824, 16777216, 0, 0, 0, 0, 0, 0, 2147483648, 73014444032, 0, 4415226380288, 103079215104, 68719476736, 0, 0, 4947802324992, 0, 0, 4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[137]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness137
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness137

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
    ((certificate.witnesses.toList.drop 137).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 137).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness137

def originalWitnessWindow137To138 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 137).take 1

theorem originalWitnessesChecked137To138 :
    (originalWitnessWindow137To138).all originalWitnessChecker = true :=
  OriginalBitwiseWitness137.archivedCoordinatePassed

#print axioms originalWitnessesChecked137To138

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness138
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[11, 13, 19, 23], [1, 2, 3, 5, 6, 7, 9, 10, 31, 33, 34, 35, 38, 39, 41, 47, 49, 50, 51, 53, 55, 58], #[0, 2, 4, 8, 0, 9007199254741024, 274877907008, 128, 0, 2199023256064, 288230376151712768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 2207613190144, 292057776128, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 140737488355328, 0, 9570149208162304, 289356276058554368, 11258999068426240, 0, 9007199254740992, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[138]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness138
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness138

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
    ((certificate.witnesses.toList.drop 138).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 138).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness138

def originalWitnessWindow138To139 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 138).take 1

theorem originalWitnessesChecked138To139 :
    (originalWitnessWindow138To139).all originalWitnessChecker = true :=
  OriginalBitwiseWitness138.archivedCoordinatePassed

#print axioms originalWitnessesChecked138To139

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness139
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[5, 6, 11, 16, 19, 21], [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 23, 26, 27, 28, 31, 33, 34, 35, 38, 43, 45, 47, 48, 49, 51, 53, 55, 56], #[1, 2, 4, 8, 0, 9007199254741024, 274877907008, 128, 72057594037928192, 0, 67109888, 2048, 268439552, 35184372097024, 0, 32768, 268500992, 0, 67371008, 0, 0, 0, 0, 75497472, 0, 0, 67108864, 402653184, 268435456, 0, 0, 2147483648, 0, 35192962023424, 292057776128, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 140737488355328, 72339069014638592, 9570149208162304, 0, 11258999068426240, 0, 9007199254740992, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[139]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness139
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness139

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
    ((certificate.witnesses.toList.drop 139).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 139).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness139

def originalWitnessWindow139To140 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 139).take 1

theorem originalWitnessesChecked139To140 :
    (originalWitnessWindow139To140).all originalWitnessChecker = true :=
  OriginalBitwiseWitness139.archivedCoordinatePassed

#print axioms originalWitnessesChecked139To140

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness140
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[18, 23, 29, 30], [0, 2, 3, 4, 6, 7, 8, 10, 47, 48, 50, 51, 52, 55, 58, 63, 64, 66, 67, 70, 71, 72], #[1, 0, 4, 8, 4503599627370512, 0, 1180591620717411303488, 128, 4722366482869645213952, 0, 288230376151712768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 4785074604081152, 0, 289356276058554368, 6755399441055744, 4503599627370496, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 9223372036854775808, 4740813226943354765312, 0, 1254378597012249509888, 1328165573307087716352, 0, 0, 1180591620717411303424, 7083549724304467820544, 4722366482869645213696, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[140]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness140
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness140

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
    ((certificate.witnesses.toList.drop 140).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 140).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness140

def originalWitnessWindow140To141 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 140).take 1

theorem originalWitnessesChecked140To141 :
    (originalWitnessWindow140To141).all originalWitnessChecker = true :=
  OriginalBitwiseWitness140.archivedCoordinatePassed

#print axioms originalWitnessesChecked140To141

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness141
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[1, 5, 29, 31], [1, 2, 3, 5, 6, 7, 9, 10, 15, 17, 18, 19, 21, 23, 26, 63, 65, 66, 67, 70, 71, 73], #[0, 2, 4, 8, 0, 2097184, 1180591620717411303488, 128, 0, 9444732965739290427904, 67109888, 0, 0, 0, 0, 32768, 0, 2228224, 67371008, 2621440, 0, 2097152, 0, 75497472, 0, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 9481626453886709530624, 1254378597012249509888, 1328165573307087716352, 0, 0, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[141]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness141
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness141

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
    ((certificate.witnesses.toList.drop 141).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 141).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness141

def originalWitnessWindow141To142 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 141).take 1

theorem originalWitnessesChecked141To142 :
    (originalWitnessWindow141To142).all originalWitnessChecker = true :=
  OriginalBitwiseWitness141.archivedCoordinatePassed

#print axioms originalWitnessesChecked141To142

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness142
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[3, 8, 23, 24], [0, 2, 7, 8, 10, 11, 12, 14, 15, 16, 18, 23, 24, 27, 30, 47, 48, 50, 55, 58, 59, 60], #[1, 0, 4, 0, 0, 0, 0, 128, 16777472, 0, 288230376151712768, 2048, 1152921504606851072, 0, 1073758208, 32768, 16842752, 0, 1074003968, 0, 0, 0, 0, 25165824, 16777216, 0, 0, 1207959552, 0, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 1153202979583557632, 0, 289356276058554368, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 1729382256910270464, 1152921504606846976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[142]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness142
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness142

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
    ((certificate.witnesses.toList.drop 142).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 142).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness142

def originalWitnessWindow142To143 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 142).take 1

theorem originalWitnessesChecked142To143 :
    (originalWitnessWindow142To143).all originalWitnessChecker = true :=
  OriginalBitwiseWitness142.archivedCoordinatePassed

#print axioms originalWitnessesChecked142To143

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness143
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[2, 7, 10, 13, 14, 23, 25, 26], [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 27, 29, 31, 33, 34, 35, 37, 39, 41, 42, 47, 49, 50, 55, 58, 59, 61, 62], #[0, 2, 4, 8, 0, 137438953504, 4194368, 128, 0, 2199023256064, 1024, 2048, 0, 8192, 4611686018427404288, 32768, 0, 537001984, 4456448, 4718592, 0, 0, 4194304, 0, 0, 0, 0, 671088640, 0, 536870912, 0, 2147483648, 0, 8589934592, 4415226380288, 171798691840, 0, 137438953472, 0, 549755813888, 0, 2199023255552, 4398046511104, 0, 0, 0, 0, 140737488355328, 0, 2306405959167115264, 1125899906842624, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 2305843009213693952, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[143]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness143
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness143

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
    ((certificate.witnesses.toList.drop 143).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 143).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness143

def originalWitnessWindow143To144 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 143).take 1

theorem originalWitnessesChecked143To144 :
    (originalWitnessWindow143To144).all originalWitnessChecker = true :=
  OriginalBitwiseWitness143.archivedCoordinatePassed

#print axioms originalWitnessesChecked143To144

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness144
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[18, 25, 28, 33], [0, 1, 3, 4, 5, 11, 12, 13, 47, 48, 49, 51, 52, 59, 61, 63, 64, 65, 67, 69, 75, 76], #[1, 2, 0, 8, 4503599627370512, 590295810358705651744, 0, 0, 0, 0, 0, 2048, 75557863725914323423232, 2305843009213702144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 4785074604081152, 2306405959167115264, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 9223372036854775808, 75576310469988032970752, 627189298506124754944, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 113336795588871485128704, 75557863725914323419136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[144]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness144
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness144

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
    ((certificate.witnesses.toList.drop 144).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 144).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness144

def originalWitnessWindow144To145 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 144).take 1

theorem originalWitnessesChecked144To145 :
    (originalWitnessWindow144To145).all originalWitnessChecker = true :=
  OriginalBitwiseWitness144.archivedCoordinatePassed

#print axioms originalWitnessesChecked144To145

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness145
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[19, 23, 29, 31], [1, 2, 3, 5, 6, 7, 9, 10, 47, 49, 50, 51, 53, 55, 58, 63, 65, 66, 67, 70, 71, 73], #[0, 2, 4, 8, 0, 9007199254741024, 1180591620717411303488, 128, 0, 9444732965739290427904, 288230376151712768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 9570149208162304, 289356276058554368, 11258999068426240, 0, 9007199254740992, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 9223372036854775808, 0, 9481626453886709530624, 1254378597012249509888, 1328165573307087716352, 0, 0, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[145]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness145
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness145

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
    ((certificate.witnesses.toList.drop 145).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 145).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness145

def originalWitnessWindow145To146 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 145).take 1

theorem originalWitnessesChecked145To146 :
    (originalWitnessWindow145To146).all originalWitnessChecker = true :=
  OriginalBitwiseWitness145.archivedCoordinatePassed

#print axioms originalWitnessesChecked145To146

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness146
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[5, 6, 11, 13, 18, 25], [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 23, 26, 27, 28, 31, 33, 34, 35, 38, 39, 41, 47, 48, 49, 51, 52, 59, 61], #[1, 2, 4, 8, 4503599627370512, 0, 274877907008, 128, 0, 2199023256064, 67109888, 2048, 268439552, 2305843009213702144, 0, 32768, 268500992, 0, 67371008, 0, 0, 0, 0, 75497472, 0, 0, 67108864, 402653184, 268435456, 0, 0, 2147483648, 0, 2207613190144, 292057776128, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 140737488355328, 4785074604081152, 2306405959167115264, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[146]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness146
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness146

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
    ((certificate.witnesses.toList.drop 146).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 146).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness146

def originalWitnessWindow146To147 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 146).take 1

theorem originalWitnessesChecked146To147 :
    (originalWitnessWindow146To147).all originalWitnessChecker = true :=
  OriginalBitwiseWitness146.archivedCoordinatePassed

#print axioms originalWitnessesChecked146To147

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness147
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[2, 4, 10, 17, 23, 25], [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 23, 25, 31, 33, 34, 35, 37, 43, 46, 47, 49, 50, 55, 58, 59, 61], #[0, 2, 4, 8, 0, 137438953504, 4194368, 128, 0, 33554944, 288230376151712768, 2048, 0, 2305843009213702144, 70368744194048, 32768, 0, 33685504, 4456448, 4718592, 0, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 2147483648, 0, 146028888064, 70385924046848, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 140737488355328, 0, 2306405959167115264, 289356276058554368, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 2882303761517117440, 0, 2305843009213693952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[147]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness147
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness147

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
    ((certificate.witnesses.toList.drop 147).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 147).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness147

def originalWitnessWindow147To148 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 147).take 1

theorem originalWitnessesChecked147To148 :
    (originalWitnessWindow147To148).all originalWitnessChecker = true :=
  OriginalBitwiseWitness147.archivedCoordinatePassed

#print axioms originalWitnessesChecked147To148

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness148
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 41 := ⟨[5, 7, 14, 16, 17, 22], [1, 2, 7, 9, 10, 11, 13, 14, 15, 17, 18, 23, 26, 27, 29, 31, 33, 34, 39, 42, 43, 45, 46, 47, 49, 55, 57], #[0, 2, 4, 0, 0, 0, 0, 128, 0, 9444877083126423093760, 1024, 2048, 0, 8192, 70368744194048, 32768, 0, 537001984, 67371008, 0, 0, 0, 0, 75497472, 0, 0, 67108864, 671088640, 0, 536870912, 0, 2147483648, 0, 35192962023424, 17179869184, 0, 0, 0, 0, 4947802324992, 0, 0, 4398046511104, 8796093022208, 0, 35184372088832, 70368744177664, 11852213917790482104962, 0, 9481771134232385683970, 0, 0, 0, 0, 0, 11806096353908028867200, 0, 9444877083126423093760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[148]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness148
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness148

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
    ((certificate.witnesses.toList.drop 148).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 148).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness148

def originalWitnessWindow148To149 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 148).take 1

theorem originalWitnessesChecked148To149 :
    (originalWitnessWindow148To149).all originalWitnessChecker = true :=
  OriginalBitwiseWitness148.archivedCoordinatePassed

#print axioms originalWitnessesChecked148To149

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow149To173 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 149).take 24

theorem originalWitnessesChecked149To173 :
    (originalWitnessWindow149To173).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked149To173

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow173To197 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 173).take 24

theorem originalWitnessesChecked173To197 :
    (originalWitnessWindow173To197).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked173To197

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow197To221 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 197).take 24

theorem originalWitnessesChecked197To221 :
    (originalWitnessWindow197To221).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked197To221

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow221To245 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 221).take 24

theorem originalWitnessesChecked221To245 :
    (originalWitnessWindow221To245).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked221To245

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow245To269 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 245).take 24

theorem originalWitnessesChecked245To269 :
    (originalWitnessWindow245To269).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked245To269

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow269To293 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 269).take 24

theorem originalWitnessesChecked269To293 :
    (originalWitnessWindow269To293).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked269To293

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow293To317 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 293).take 24

theorem originalWitnessesChecked293To317 :
    (originalWitnessWindow293To317).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked293To317

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow317To341 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 317).take 24

theorem originalWitnessesChecked317To341 :
    (originalWitnessWindow317To341).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked317To341

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow341To365 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 341).take 24

theorem originalWitnessesChecked341To365 :
    (originalWitnessWindow341To365).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked341To365

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow365To389 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 365).take 24

theorem originalWitnessesChecked365To389 :
    (originalWitnessWindow365To389).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked365To389

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow389To413 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 389).take 24

theorem originalWitnessesChecked389To413 :
    (originalWitnessWindow389To413).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked389To413

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow413To437 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 413).take 24

theorem originalWitnessesChecked413To437 :
    (originalWitnessWindow413To437).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked413To437

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow437To461 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 437).take 24

theorem originalWitnessesChecked437To461 :
    (originalWitnessWindow437To461).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked437To461

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow461To485 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 461).take 24

theorem originalWitnessesChecked461To485 :
    (originalWitnessWindow461To485).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked461To485

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow485To509 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 485).take 24

theorem originalWitnessesChecked485To509 :
    (originalWitnessWindow485To509).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked485To509

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow509To519 :
    List (BaseCocycleCoordinateWitness 12 93 41) :=
  (certificate.witnesses.toList.drop 509).take 10

theorem originalWitnessesChecked509To519 :
    (originalWitnessWindow509To519).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked509To519

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202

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
      originalWitnessWindow109To110 ++
      originalWitnessWindow110To111 ++
      originalWitnessWindow111To112 ++
      originalWitnessWindow112To113 ++
      originalWitnessWindow113To114 ++
      originalWitnessWindow114To115 ++
      originalWitnessWindow115To116 ++
      originalWitnessWindow116To117 ++
      originalWitnessWindow117To118 ++
      originalWitnessWindow118To119 ++
      originalWitnessWindow119To120 ++
      originalWitnessWindow120To121 ++
      originalWitnessWindow121To122 ++
      originalWitnessWindow122To123 ++
      originalWitnessWindow123To124 ++
      originalWitnessWindow124To125 ++
      originalWitnessWindow125To126 ++
      originalWitnessWindow126To127 ++
      originalWitnessWindow127To128 ++
      originalWitnessWindow128To129 ++
      originalWitnessWindow129To130 ++
      originalWitnessWindow130To131 ++
      originalWitnessWindow131To132 ++
      originalWitnessWindow132To133 ++
      originalWitnessWindow133To134 ++
      originalWitnessWindow134To135 ++
      originalWitnessWindow135To136 ++
      originalWitnessWindow136To137 ++
      originalWitnessWindow137To138 ++
      originalWitnessWindow138To139 ++
      originalWitnessWindow139To140 ++
      originalWitnessWindow140To141 ++
      originalWitnessWindow141To142 ++
      originalWitnessWindow142To143 ++
      originalWitnessWindow143To144 ++
      originalWitnessWindow144To145 ++
      originalWitnessWindow145To146 ++
      originalWitnessWindow146To147 ++
      originalWitnessWindow147To148 ++
      originalWitnessWindow148To149 ++
      originalWitnessWindow149To173 ++
      originalWitnessWindow173To197 ++
      originalWitnessWindow197To221 ++
      originalWitnessWindow221To245 ++
      originalWitnessWindow245To269 ++
      originalWitnessWindow269To293 ++
      originalWitnessWindow293To317 ++
      originalWitnessWindow317To341 ++
      originalWitnessWindow341To365 ++
      originalWitnessWindow365To389 ++
      originalWitnessWindow389To413 ++
      originalWitnessWindow413To437 ++
      originalWitnessWindow437To461 ++
      originalWitnessWindow461To485 ++
      originalWitnessWindow485To509 ++
      originalWitnessWindow509To519 := by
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
      originalWitnessesChecked109To110,
      originalWitnessesChecked110To111,
      originalWitnessesChecked111To112,
      originalWitnessesChecked112To113,
      originalWitnessesChecked113To114,
      originalWitnessesChecked114To115,
      originalWitnessesChecked115To116,
      originalWitnessesChecked116To117,
      originalWitnessesChecked117To118,
      originalWitnessesChecked118To119,
      originalWitnessesChecked119To120,
      originalWitnessesChecked120To121,
      originalWitnessesChecked121To122,
      originalWitnessesChecked122To123,
      originalWitnessesChecked123To124,
      originalWitnessesChecked124To125,
      originalWitnessesChecked125To126,
      originalWitnessesChecked126To127,
      originalWitnessesChecked127To128,
      originalWitnessesChecked128To129,
      originalWitnessesChecked129To130,
      originalWitnessesChecked130To131,
      originalWitnessesChecked131To132,
      originalWitnessesChecked132To133,
      originalWitnessesChecked133To134,
      originalWitnessesChecked134To135,
      originalWitnessesChecked135To136,
      originalWitnessesChecked136To137,
      originalWitnessesChecked137To138,
      originalWitnessesChecked138To139,
      originalWitnessesChecked139To140,
      originalWitnessesChecked140To141,
      originalWitnessesChecked141To142,
      originalWitnessesChecked142To143,
      originalWitnessesChecked143To144,
      originalWitnessesChecked144To145,
      originalWitnessesChecked145To146,
      originalWitnessesChecked146To147,
      originalWitnessesChecked147To148,
      originalWitnessesChecked148To149,
      originalWitnessesChecked149To173,
      originalWitnessesChecked173To197,
      originalWitnessesChecked197To221,
      originalWitnessesChecked221To245,
      originalWitnessesChecked245To269,
      originalWitnessesChecked269To293,
      originalWitnessesChecked293To317,
      originalWitnessesChecked317To341,
      originalWitnessesChecked341To365,
      originalWitnessesChecked365To389,
      originalWitnessesChecked389To413,
      originalWitnessesChecked413To437,
      originalWitnessesChecked437To461,
      originalWitnessesChecked461To485,
      originalWitnessesChecked485To509,
      originalWitnessesChecked509To519, Bool.and_self]

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 41
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial202
