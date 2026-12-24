module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness009

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[5, 9, 13, 16], [2, 3, 8, 10, 11, 12, 14, 15, 16, 19, 20, 21, 24, 25, 27, 42, 45, 46, 47, 49, 51, 54, 55, 58, 60, 62, 64, 67, 69, 71], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 562949953422336, 16779264, 4096, 0, 2365794927453384228864, 18014398509514752, 65536, 0, 0, 2508757194024633761792, 17825792, 18874368, 0, 0, 16777216, 2951479051793696030720, 0, 2361183241434956824576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 0, 598134325510144, 18084767253659648, 703687441776640, 0, 562949953421312, 0, 20266198323167232, 0, 0, 18014398509481984, 3123588615153287516164, 0, 0, 2513657110419212877828, 0, 2957243659316730286080, 0, 2365794927453384228864, 0, 3117499748457082585088, 0, 0, 2508757194024633761792, 0, 2951479051793696030720, 0, 2361183241434956824576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[9]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness009
