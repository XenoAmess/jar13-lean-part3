module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness000

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[4, 8, 12, 15], [1, 2, 8, 9, 10, 12, 13, 14, 16, 18, 19, 21, 23, 25, 26, 42, 44, 45, 47, 48, 51, 53, 55, 57, 60, 61, 64, 66, 69, 70], #[0, 2, 4, 0, 0, 0, 0, 0, 256, 281474976711168, 8389632, 0, 4096, 1182897463726692114432, 9007199254757376, 0, 65536, 0, 1254378597012316880896, 8912896, 0, 10485760, 0, 8388608, 0, 1770887431076217618432, 1180591620717478412288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 299067162755072, 9042383626829824, 0, 422212465065984, 281474976710656, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 1866760059943681077250, 0, 1256828555209606438914, 0, 0, 1774346195590038171648, 1182897463726692114432, 0, 0, 1863121151444765704192, 0, 1254378597012316880896, 0, 0, 1770887431076217618432, 1180591620717478412288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[0]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 131) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 131).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness000
