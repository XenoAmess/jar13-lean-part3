module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness013

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[5, 13, 18, 29], [1, 2, 8, 9, 10, 12, 13, 16, 18, 19, 21, 23, 25, 26, 42, 44, 47, 48, 51, 61, 62, 63, 64, 65, 67, 68, 69, 70, 79, 83, 85, 88, 95, 97, 101, 103, 110, 112], #[0, 2, 68455182752762651025885637444868, 0, 0, 0, 0, 0, 256, 281474976711168, 45636814292559012053877268677888, 0, 4096, 67117056, 0, 0, 65536, 0, 67371008, 60849085723227548631099259813888, 0, 40566057149113513659245529137152, 0, 40566057149113513659245529137152, 0, 100663296, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 299067162755072, 0, 0, 422212465065984, 281474976710656, 0, 0, 5192455343874075839215782678495232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 68455182752762651025885635281924, 45636814292559012053877266580480, 45636814292559012053877266580480, 5202596858161022173985467472560128, 0, 60849085723227548631099257651200, 60849085723227548631099257651200, 40566057149113513659245527040000, 40566057149113513659245527040000, 0, 0, 0, 0, 0, 0, 0, 0, 6490569174402428605722531853238272, 0, 0, 0, 5192455343874075836963982864809984, 0, 6503246028575464549000368959279108, 0, 0, 5202596858161022176237267286249472, 0, 0, 0, 0, 0, 0, 6490569174402428607978729713434624, 0, 5192455343874075839215782678495232, 0, 0, 0, 6503246028575464546744171099078660, 0, 5202596858161022173985467472560128, 0, 0, 0, 0, 0, 0, 6490569174402428605722531853238272, 0, 5192455343874075836963982864809984]⟩

theorem originalAddress : certificate.witnesses[13]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 113) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 113).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness013
