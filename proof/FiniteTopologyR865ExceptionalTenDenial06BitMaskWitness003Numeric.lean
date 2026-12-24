module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness003

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[4, 11, 19, 26], [2, 3, 8, 11, 12, 14, 15, 16, 19, 20, 21, 24, 25, 27, 29, 33, 34, 38, 41, 61, 62, 63, 65, 66, 67, 68, 71, 72, 73, 75, 85, 87, 92, 93, 101, 102, 107, 108], #[0, 0, 114091997048918778174136415506436, 8, 0, 0, 0, 0, 256, 0, 0, 16779264, 4096, 0, 91273628588715139202128046739456, 2199023288320, 65536, 0, 0, 101415142875882837152497169661952, 17825792, 18874368, 0, 0, 16777216, 81132114301768802180643438985216, 0, 81132114301768802180643438985216, 0, 536870912, 0, 0, 0, 2207613190144, 324528457292077805414312598044672, 0, 0, 0, 2473901162496, 0, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 114091997048918778174136381882372, 329599214435523303808927157715968, 0, 91273628588715139202128013180928, 91273628588715139202128013180928, 101415142875882837152497136041984, 101415142875882837152497136041984, 0, 0, 81132114301768802180643405430784, 81132114301768802180643405430784, 486792685909782509224195191209984, 0, 324528457292077805414295418175488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 494398782939317611618999285581060, 0, 329599214435523303808944337585408, 0, 0, 0, 0, 486792685909782509224212907950080, 324528457292077805414312598044672, 0, 0, 0, 0, 0, 0, 0, 494398782939317611618981568840708, 329599214435523303808927157715968, 0, 0, 0, 0, 486792685909782509224195191209984, 324528457292077805414295418175488, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness003
