module

public import FiniteTopologyR865ExceptionalTenDenial08BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08.BitMaskWitness018

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 81 33 := ⟨[3, 14, 18, 20, 29, 31, 32], [1, 2, 8, 9, 10, 12, 13, 14, 16, 18, 21, 22, 29, 32, 38, 40, 42, 44, 45, 47, 49, 51, 52, 55, 59, 61, 65, 67, 69, 71, 72, 73, 74, 76, 77, 79, 80], #[0, 2, 4, 0, 0, 0, 0, 0, 256, 4194816, 562949953422336, 0, 4096, 4503599627378688, 1099511644160, 0, 65536, 0, 4456448, 0, 0, 6291456, 4194304, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 1103806595072, 0, 0, 0, 0, 0, 1374389534720, 0, 1099511627776, 0, 4398046511104, 0, 4521191813414912, 598134325510144, 0, 703687441776640, 0, 562949953421312, 0, 6755399441055744, 4503599627370496, 0, 0, 99760604440171114397696, 0, 0, 0, 80280806669536808927232, 0, 151708329105196566183936, 0, 0, 0, 644639918399853990772736, 0, 1218518126532958141546496, 0, 590295810358705651712, 0, 644603024911706571669504, 80280230208783968632832, 1218370552580368465133568, 99759991950621255139328, 0, 80280230208783968632832, 151706023262187352489984, 0, 644603024911706571669504, 1218370552580368465133568]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial08.BitMaskWitness018
