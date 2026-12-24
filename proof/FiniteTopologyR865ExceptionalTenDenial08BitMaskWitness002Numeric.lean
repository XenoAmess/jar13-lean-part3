module

public import FiniteTopologyR865ExceptionalTenDenial08BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08.BitMaskWitness002

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 81 33 := ⟨[5, 8, 18, 21, 22, 26], [2, 3, 8, 10, 11, 12, 14, 15, 16, 19, 20, 21, 24, 25, 28, 42, 45, 46, 47, 49, 51, 53, 54, 61, 62, 65, 66], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 562949953422336, 16779264, 4096, 0, 9007199254757376, 32768, 65536, 0, 0, 73786976294981337088, 1048576, 18874368, 0, 0, 16777216, 301989888, 0, 0, 268435456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 0, 35184372088832, 18084767253659648, 703687441776640, 0, 562949953421312, 0, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 117597993470077261060, 78398662313408742404, 0, 0, 110680464442436157440, 73786976294981337088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08.BitMaskWitness002
