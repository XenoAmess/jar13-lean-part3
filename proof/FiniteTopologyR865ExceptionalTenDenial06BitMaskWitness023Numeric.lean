module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness023

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[3, 10, 25, 26], [1, 8, 9, 12, 13, 16, 18, 21, 22, 25, 29, 31, 34, 38, 39, 61, 63, 65, 67, 71, 73, 75, 85, 87, 88, 89, 91, 92, 93, 101, 102, 103, 104, 106, 107, 108], #[0, 2, 0, 0, 0, 0, 0, 0, 256, 4194816, 0, 0, 4096, 549755822080, 0, 0, 65536, 0, 4456448, 0, 0, 6291456, 4194304, 0, 0, 81132114301768802180643438985216, 0, 0, 0, 536870912, 0, 551903297536, 0, 0, 324528457292077805414312598044672, 0, 0, 0, 824633720832, 549755813888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 0, 329599214435523303808927157715968, 0, 91273628588715139202128013180928, 0, 101415142875882837152497136041984, 0, 0, 0, 81132114301768802180643405430784, 0, 486792685909782509224195191209984, 0, 324528457292077805414295418175488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 0, 329599214435523303808927157715968, 91273628588715139202128013180928, 101415142875882837152497136041984, 0, 81132114301768802180643405430784, 486792685909782509224195191209984, 324528457292077805414295418175488, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 329599214435523303808927157715968, 91273628588715139202128013180928, 101415142875882837152497136041984, 0, 81132114301768802180643405430784, 486792685909782509224195191209984, 324528457292077805414295418175488, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness023
