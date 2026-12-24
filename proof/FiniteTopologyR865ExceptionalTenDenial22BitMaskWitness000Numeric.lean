module

public import FiniteTopologyR865ExceptionalTenDenial22BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial22.BitMaskWitness000

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 81 24 := ⟨[10, 11, 13, 15, 17, 19], [1, 2, 3, 8, 9, 11, 12, 13, 14, 15, 29, 31, 33, 34, 37, 38, 39, 41, 42, 44, 45, 46, 47, 48, 50, 51, 53], #[0, 2, 33904540554162190, 8, 0, 0, 0, 0, 256, 281474976711168, 0, 2048, 4096, 549755822080, 33776997205340160, 2199023288320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 551903297536, 0, 8589934592, 154618822656, 0, 0, 137438953472, 274877906944, 549755813888, 0, 2199023255552, 4398046511104, 0, 299067162755072, 33904540554100736, 1196268651020288, 140737488355328, 281474976710656, 0, 1125899906842624, 33776997205278720, 0, 33776997205278720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[0]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 81) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 81).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial22.BitMaskWitness000
