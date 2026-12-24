module

public import R865MarkedCore210Part001
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial210MaskPermissionsTreeWindow001
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness001
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 80 27 := ⟨[4, 5, 8, 9, 11, 22], [2, 3, 4, 6, 7, 8, 10, 11, 16, 19, 20, 21, 25, 27, 28, 29, 32, 33, 34, 36, 37, 38, 40, 66, 67, 69, 70], #[0, 0, 4, 8, 16, 0, 68719476800, 137438953600, 256, 0, 1024, 268437504, 0, 0, 0, 0, 65536, 0, 0, 134742016, 269484032, 1180591620717442760704, 0, 0, 0, 33554432, 0, 134217728, 268435456, 536870912, 0, 0, 4294967296, 146028888064, 17179869184, 0, 68719476736, 137438953472, 1374389534720, 0, 1099511627776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1992248359960664932606, 1328165573307119173872, 0, 1770887431076150312960, 1180591620717442760704, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[1]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 80) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 80).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness001
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness001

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
    ((certificate.witnesses.toList.drop 1).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 1).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness001

def originalWitnessWindow001To002 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 1).take 1

theorem originalWitnessesChecked001To002 :
    (originalWitnessWindow001To002).all originalWitnessChecker = true :=
  OriginalBitwiseWitness001.archivedCoordinatePassed

#print axioms originalWitnessesChecked001To002

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 80 27 := ⟨[1, 5, 9, 11], [2, 3, 4, 6, 7, 8, 10, 11, 16, 19, 20, 21, 23, 25, 28, 29, 32, 33, 34, 37, 38, 40], #[0, 0, 4, 8, 16, 0, 8388672, 137438953600, 256, 0, 1099511628800, 268437504, 0, 0, 0, 0, 65536, 0, 0, 8912896, 269484032, 10485760, 0, 8388608, 0, 301989888, 0, 0, 268435456, 536870912, 0, 0, 1103806595072, 146028888064, 154618822656, 0, 0, 137438953472, 1374389534720, 0, 1099511627776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 80) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 80).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness002
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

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
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 2).take 1

theorem originalWitnessesChecked002To003 :
    (originalWitnessWindow002To003).all originalWitnessChecker = true :=
  OriginalBitwiseWitness002.archivedCoordinatePassed

#print axioms originalWitnessesChecked002To003

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 80 27 := ⟨[2, 3, 7, 12], [1, 3, 4, 5, 7, 8, 9, 11, 16, 18, 20, 21, 24, 25, 26, 29, 31, 33, 34, 35, 38, 41], #[0, 2, 0, 8, 16, 34359738400, 0, 16777344, 256, 67109376, 0, 2199023257600, 0, 0, 0, 0, 65536, 0, 67371008, 0, 17825792, 18874368, 0, 0, 16777216, 100663296, 67108864, 0, 0, 536870912, 0, 36507222016, 0, 2207613190144, 51539607552, 34359738368, 0, 0, 2473901162496, 0, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 80) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 80).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness003
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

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
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 3).take 1

theorem originalWitnessesChecked003To004 :
    (originalWitnessWindow003To004).all originalWitnessChecker = true :=
  OriginalBitwiseWitness003.archivedCoordinatePassed

#print axioms originalWitnessesChecked003To004

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 80 27 := ⟨[4, 5, 8, 9, 12, 22], [2, 3, 4, 6, 7, 8, 10, 11, 16, 19, 20, 21, 25, 27, 28, 29, 32, 33, 34, 36, 37, 38, 41, 66, 67, 69, 70], #[0, 0, 4, 8, 16, 0, 68719476800, 137438953600, 256, 0, 134218752, 2048, 0, 0, 0, 0, 65536, 0, 0, 134742016, 269484032, 1180591620717442760704, 0, 0, 0, 33554432, 0, 134217728, 268435456, 536870912, 0, 0, 73014444032, 8589934592, 17179869184, 0, 68719476736, 137438953472, 2473901162496, 0, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1992248359960664932606, 1328165573307119173872, 0, 1770887431076150312960, 1180591620717442760704, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 80) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 80).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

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
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 4).take 1

theorem originalWitnessesChecked004To005 :
    (originalWitnessWindow004To005).all originalWitnessChecker = true :=
  OriginalBitwiseWitness004.archivedCoordinatePassed

#print axioms originalWitnessesChecked004To005

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow005To029 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 5).take 24

theorem originalWitnessesChecked005To029 :
    (originalWitnessWindow005To029).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked005To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow029To053 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 29).take 24

theorem originalWitnessesChecked029To053 :
    (originalWitnessWindow029To053).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked029To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow053To077 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 53).take 24

theorem originalWitnessesChecked053To077 :
    (originalWitnessWindow053To077).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked053To077

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow077To101 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 77).take 24

theorem originalWitnessesChecked077To101 :
    (originalWitnessWindow077To101).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked077To101

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow101To125 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 101).take 24

theorem originalWitnessesChecked101To125 :
    (originalWitnessWindow101To125).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked101To125

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow125To149 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 125).take 24

theorem originalWitnessesChecked125To149 :
    (originalWitnessWindow125To149).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked125To149

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow149To173 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 149).take 24

theorem originalWitnessesChecked149To173 :
    (originalWitnessWindow149To173).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked149To173

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow173To197 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 173).take 24

theorem originalWitnessesChecked173To197 :
    (originalWitnessWindow173To197).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked173To197

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow197To221 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 197).take 24

theorem originalWitnessesChecked197To221 :
    (originalWitnessWindow197To221).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked197To221

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow221To226 :
    List (BaseCocycleCoordinateWitness 13 80 27) :=
  (certificate.witnesses.toList.drop 221).take 5

theorem originalWitnessesChecked221To226 :
    (originalWitnessWindow221To226).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked221To226

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210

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
      originalWitnessWindow005To029 ++
      originalWitnessWindow029To053 ++
      originalWitnessWindow053To077 ++
      originalWitnessWindow077To101 ++
      originalWitnessWindow101To125 ++
      originalWitnessWindow125To149 ++
      originalWitnessWindow149To173 ++
      originalWitnessWindow173To197 ++
      originalWitnessWindow197To221 ++
      originalWitnessWindow221To226 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To001,
      originalWitnessesChecked001To002,
      originalWitnessesChecked002To003,
      originalWitnessesChecked003To004,
      originalWitnessesChecked004To005,
      originalWitnessesChecked005To029,
      originalWitnessesChecked029To053,
      originalWitnessesChecked053To077,
      originalWitnessesChecked077To101,
      originalWitnessesChecked101To125,
      originalWitnessesChecked125To149,
      originalWitnessesChecked149To173,
      originalWitnessesChecked173To197,
      originalWitnessesChecked197To221,
      originalWitnessesChecked221To226, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 27
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210
