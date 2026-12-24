module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness012

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[10, 13, 20, 29], [1, 2, 8, 9, 10, 12, 13, 29, 31, 32, 34, 36, 38, 39, 42, 44, 47, 48, 51, 61, 62, 63, 64, 65, 73, 74, 75, 76, 79, 83, 85, 88, 95, 97, 101, 103, 110, 112], #[0, 2, 494398782939317611618999285581060, 0, 0, 0, 0, 0, 256, 281474976711168, 329599214435523303808944337585408, 0, 4096, 549755822080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 551903297536, 486792685909782509224212907950080, 0, 324528457292077805414312598044672, 0, 324528457292077805414312598044672, 0, 824633720832, 549755813888, 0, 0, 4398046511104, 0, 299067162755072, 0, 0, 422212465065984, 281474976710656, 0, 0, 5192455343874075839215782678495232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 494398782939317611618981568840708, 329599214435523303808927157715968, 329599214435523303808927157715968, 5202596858161022173985467472560128, 0, 0, 0, 0, 0, 0, 0, 486792685909782509224195191209984, 486792685909782509224195191209984, 324528457292077805414295418175488, 324528457292077805414295418175488, 0, 0, 6490569174402428605722531853238272, 0, 0, 0, 5192455343874075836963982864809984, 0, 6503246028575464549000368959279108, 0, 0, 5202596858161022176237267286249472, 0, 0, 0, 0, 0, 0, 6490569174402428607978729713434624, 0, 5192455343874075839215782678495232, 0, 0, 0, 6503246028575464546744171099078660, 0, 5202596858161022173985467472560128, 0, 0, 0, 0, 0, 0, 6490569174402428605722531853238272, 0, 5192455343874075836963982864809984]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness012
