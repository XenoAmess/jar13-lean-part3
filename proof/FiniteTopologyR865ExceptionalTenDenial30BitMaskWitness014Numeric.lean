module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness014

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[9, 13, 20, 22], [2, 3, 8, 10, 11, 12, 14, 15, 29, 32, 33, 34, 37, 38, 40, 42, 45, 46, 47, 49, 51, 54, 73, 75, 76, 77, 80, 81, 83, 85, 87, 88, 89, 92, 93, 95], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 562949953422336, 85070632300006792252145635618654783488, 4096, 0, 680731211899527452505889746850200698880, 18014398509514752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 0, 0, 683400053752619734414414672937514696704, 90387546818757216767904737844820705280, 95704461337507641283663840070986629120, 0, 0, 85070632300006792252145635618654781440, 850914014874409315626597576039716618240, 0, 680731211899527452501278060831773294592, 0, 4398046511104, 0, 0, 598134325510144, 18084767253659648, 703687441776640, 0, 562949953421312, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 0, 683400053752619734414414672937514696704, 90387546818757216767904737844820705280, 95704461337507641283663840070986629120, 0, 0, 85070632300006792252145635618654781440, 850914014874409315626597576039716618240, 0, 680731211899527452501278060831773294592, 0, 664614156387478035941212590645968896, 0, 683400053752619734414414672937514696704, 90387546818757216767904737844820705280, 95704461337507641283663840070986629120, 0, 0, 85070632300006792252145635618654781440, 850914014874409315626597576039716618240, 0, 680731211899527452501278060831773294592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[14]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness014
