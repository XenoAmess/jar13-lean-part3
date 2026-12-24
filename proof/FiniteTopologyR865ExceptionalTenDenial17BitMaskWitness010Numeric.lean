module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness010

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[7, 8, 12, 18], [1, 2, 8, 9, 10, 12, 13, 14, 16, 18, 19, 21, 23, 25, 26, 29, 31, 32, 34, 35, 38, 40, 55, 56, 58, 59, 61, 62, 64, 65, 79, 80, 82, 83, 85, 86, 88, 89], #[0, 2, 4, 0, 0, 0, 0, 0, 256, 34359738880, 37469948899730916352, 0, 4096, 628641426199607170914328576, 1099511644160, 0, 65536, 0, 696341272098026404698128384, 41505174165855404032, 0, 55340232221139140608, 0, 36893488147427491840, 0, 928455029464035206275006464, 618970019642690137516670976, 0, 0, 536870912, 0, 36507222016, 1103806595072, 0, 51539607552, 34359738368, 0, 0, 1374389534720, 0, 1099511627776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63230538768292840708, 42153692512196756484, 0, 56204923349594277120, 37469948899730916352, 0, 62257761248780812288, 41505174165855404032, 0, 55340232221139140608, 36893488147427491840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1060832406711837100905672706, 707221604474558067270492162, 0, 942962139299410756371492864, 628641426199607170914328576, 0, 1044511908147039607047127040, 696341272098026404698128384, 0, 928455029464035206275006464, 618970019642690137516670976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[10]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 133) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 133).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness010
