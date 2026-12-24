module

public import FiniteTopologyR865ExceptionalTenDenial08BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08.BitMaskWitness000

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 81 33 := ⟨[15, 21, 23, 26, 29, 32], [2, 3, 12, 14, 15, 16, 19, 20, 29, 33, 38, 41, 42, 45, 51, 53, 55, 56, 57, 58, 59, 61, 62, 65, 66, 67, 69, 72, 73, 74, 76, 77, 80], #[0, 0, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 4096, 0, 9007199254757376, 2199023288320, 65536, 0, 0, 73786976294838730752, 288230376152760320, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 2207613190144, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 4398046511104, 0, 0, 9042383626829824, 0, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 360287970189639680, 432345564227567616, 288230376151711744, 75558440186666626842624, 0, 2305843009213693952, 78398662313265594368, 0, 0, 110680464442257309696, 73786976294838206464, 1209073393567218851119104, 0, 590295810358705651712, 0, 0, 80280230208783968632832, 1218370552580368465133568, 94447329657392904273920, 0, 75557863725914323419136, 1360041547066457821544448, 0, 0, 1208925819614629174706176]⟩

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08.BitMaskWitness000
