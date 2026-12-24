module

public import FiniteTopologyR865ExceptionalTenDenial22BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial22.BitMaskWitness021

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 81 24 := ⟨[2, 6, 10, 11, 12, 16], [1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 25, 27, 29, 31, 32, 33, 34, 37, 38, 39, 40, 42, 45, 47, 49], #[0, 2, 4, 273267298062, 0, 0, 0, 0, 256, 4194816, 563018681287680, 257698041600, 4096, 549755822080, 16384, 0, 65536, 0, 4456448, 134742016, 0, 6291456, 4194304, 0, 0, 167772160, 0, 134217728, 0, 536870912, 0, 551903297536, 1103806595072, 273267294208, 257698037760, 0, 0, 257698037760, 274877906944, 549755813888, 1099511627776, 0, 743360602637572, 0, 0, 598207348868100, 0, 703773351609600, 0, 563018681287680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial22.BitMaskWitness021
