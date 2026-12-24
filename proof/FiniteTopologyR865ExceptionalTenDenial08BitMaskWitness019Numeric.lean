module

public import FiniteTopologyR865ExceptionalTenDenial08BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08.BitMaskWitness019

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 81 33 := ⟨[5, 15, 21, 24, 26, 28, 29, 32], [2, 3, 8, 11, 12, 14, 15, 16, 19, 20, 21, 24, 29, 33, 38, 41, 42, 45, 51, 53, 55, 56, 57, 59, 60, 61, 62, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 80], #[0, 0, 4, 8, 0, 0, 0, 0, 540431955606477064, 0, 0, 360287970475935752, 4096, 0, 9007199254757376, 2199023288320, 65536, 0, 0, 73786976294838730752, 288230376437972992, 432345564549545984, 0, 0, 288230376437972992, 0, 0, 0, 0, 536870912, 0, 0, 0, 8589934592, 0, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 4398046511104, 0, 0, 9042383626829824, 0, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 1224979098644774912, 37779075978145237565440, 0, 576460752303423488, 1152921504606846976, 2305843009213693952, 78398662313265594368, 0, 0, 110680464442257309696, 73786976294838206464, 1209073393567218851119104, 0, 590295810358705651712, 0, 40140115104391984316416, 80280230208783968632832, 1218370552580368465133568, 18889465931478580854784, 37778931862957161709568, 75557863725914323419136, 1360041547066457821544448, 0, 0, 1208925819614629174706176]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08.BitMaskWitness019
