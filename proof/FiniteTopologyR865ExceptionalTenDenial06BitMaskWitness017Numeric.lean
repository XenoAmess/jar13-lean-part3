module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness017

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[11, 14, 23, 26], [2, 3, 8, 11, 12, 14, 15, 29, 33, 34, 38, 41, 42, 45, 46, 47, 50, 51, 53, 61, 62, 63, 65, 66, 73, 75, 79, 80, 83, 84, 85, 87, 92, 93, 101, 102, 107, 108], #[0, 0, 6503246028575464549000368959279108, 8, 0, 0, 0, 0, 256, 0, 0, 1125899906844672, 4096, 0, 5202596858161022176237267286249472, 2199023288320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 2207613190144, 324528457292077805414312598044672, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 4398046511104, 0, 0, 6490569174402428607978729713434624, 1196268651020288, 1266637395197952, 0, 0, 1125899906842624, 5192455343874075839215782678495232, 0, 5192455343874075839215782678495232, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 6503246028575464546744171099078660, 329599214435523303808927157715968, 0, 5202596858161022173985467472560128, 5202596858161022173985467472560128, 0, 0, 0, 0, 0, 0, 486792685909782509224195191209984, 0, 324528457292077805414295418175488, 0, 0, 0, 6490569174402428605722531853238272, 6490569174402428605722531853238272, 0, 0, 5192455343874075836963982864809984, 5192455343874075836963982864809984, 494398782939317611618999285581060, 0, 329599214435523303808944337585408, 0, 0, 0, 0, 486792685909782509224212907950080, 324528457292077805414312598044672, 0, 0, 0, 0, 0, 0, 0, 494398782939317611618981568840708, 329599214435523303808927157715968, 0, 0, 0, 0, 486792685909782509224195191209984, 324528457292077805414295418175488, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness017
