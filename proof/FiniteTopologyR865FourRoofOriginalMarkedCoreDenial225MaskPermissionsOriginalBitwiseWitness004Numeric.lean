module

public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 86 26 := ⟨[13, 14, 15, 20, 21, 22], [2, 3, 7, 8, 9, 10, 11, 12, 38, 41, 42, 46, 47, 48, 49, 50, 52, 55, 56, 60, 62, 63, 64, 65], #[0, 0, 4, 8, 0, 0, 0, 128, 140737488355584, 512, 1024, 2048, 36893488147419107328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 2199023255552, 285873023221760, 0, 0, 0, 70368744177664, 140737488355328, 281474976710656, 1688849860263936, 1125899906842624, 0, 4503599627370496, 0, 0, 18482772870728515584, 72057594037927936, 0, 0, 0, 5764607523034234880, 0, 4611686018427387904, 9223372036854775808, 18446744073709551616, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 86) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 86).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225
