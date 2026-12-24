module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness022

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[10, 13, 23, 26], [1, 2, 8, 9, 12, 13, 14, 29, 31, 34, 38, 39, 42, 44, 45, 47, 48, 51, 53, 61, 62, 63, 65, 66, 73, 75, 79, 80, 83, 84, 85, 87, 92, 93, 101, 102, 107, 108], #[0, 2, 6503246028575464549000368959279108, 0, 0, 0, 0, 0, 256, 281474976711168, 0, 0, 4096, 549755822080, 5202596858161022176237267286249472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 551903297536, 0, 0, 324528457292077805414312598044672, 0, 0, 0, 824633720832, 549755813888, 0, 0, 4398046511104, 0, 299067162755072, 6490569174402428607978729713434624, 0, 422212465065984, 281474976710656, 0, 0, 5192455343874075839215782678495232, 0, 5192455343874075839215782678495232, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 6503246028575464546744171099078660, 329599214435523303808927157715968, 0, 5202596858161022173985467472560128, 5202596858161022173985467472560128, 0, 0, 0, 0, 0, 0, 486792685909782509224195191209984, 0, 324528457292077805414295418175488, 0, 0, 0, 6490569174402428605722531853238272, 6490569174402428605722531853238272, 0, 0, 5192455343874075836963982864809984, 5192455343874075836963982864809984, 494398782939317611618999285581060, 0, 329599214435523303808944337585408, 0, 0, 0, 0, 486792685909782509224212907950080, 324528457292077805414312598044672, 0, 0, 0, 0, 0, 0, 0, 494398782939317611618981568840708, 329599214435523303808927157715968, 0, 0, 0, 0, 486792685909782509224195191209984, 324528457292077805414295418175488, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness022
