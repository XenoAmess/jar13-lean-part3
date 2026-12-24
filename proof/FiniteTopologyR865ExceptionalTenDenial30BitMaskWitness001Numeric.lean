module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness001

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[8, 12, 26, 28], [1, 2, 8, 9, 10, 12, 13, 14, 42, 44, 45, 47, 48, 51, 53, 73, 74, 75, 77, 79, 81, 82, 97, 99, 100, 102, 104, 106, 107, 119, 120, 121, 123, 125, 127, 128], #[0, 2, 4, 0, 0, 0, 0, 0, 256, 281474976711168, 42535316150003396126072817809327391744, 0, 4096, 340365605949763726252944873425100349440, 9007199254757376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 299067162755072, 9042383626829824, 0, 422212465065984, 281474976710656, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 341700026876309867207207336468757348352, 45193773409378608383952368922410352640, 0, 53169145187504245157591022261659238400, 0, 42535316150003396126072817809327390720, 0, 510548408924645589375958545623829970944, 340365605949763726250639030415886647296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 0, 341700026876309867207207336468757348352, 45193773409378608383952368922410352640, 0, 53169145187504245157591022261659238400, 0, 42535316150003396126072817809327390720, 0, 510548408924645589375958545623829970944, 340365605949763726250639030415886647296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 341700026876309867207207336468757348352, 45193773409378608383952368922410352640, 0, 53169145187504245157591022261659238400, 0, 42535316150003396126072817809327390720, 0, 510548408924645589375958545623829970944, 340365605949763726250639030415886647296, 0, 0]⟩

theorem originalAddress : certificate.witnesses[1]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness001
