module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness002

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[5, 8, 13, 15], [1, 3, 8, 9, 11, 12, 13, 15, 16, 18, 20, 21, 24, 25, 26, 42, 44, 46, 47, 48, 51, 54, 55, 57, 60, 61, 64, 66, 69, 70], #[0, 2, 0, 8, 0, 0, 0, 0, 256, 281474976711168, 0, 16779264, 4096, 1182897463726692114432, 0, 18014398509514752, 65536, 0, 1254378597012316880896, 0, 17825792, 18874368, 0, 0, 16777216, 1770887431076217618432, 1180591620717478412288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 299067162755072, 0, 18084767253659648, 422212465065984, 281474976710656, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 1866760059943681077250, 0, 1256828555209606438914, 0, 0, 1774346195590038171648, 1182897463726692114432, 0, 0, 1863121151444765704192, 0, 1254378597012316880896, 0, 0, 1770887431076217618432, 1180591620717478412288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness002
