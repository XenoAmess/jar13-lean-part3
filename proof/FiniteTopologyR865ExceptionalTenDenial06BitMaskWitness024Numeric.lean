module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness024

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[5, 8, 24, 27], [1, 8, 9, 12, 13, 16, 18, 21, 25, 26, 29, 31, 34, 35, 38, 61, 63, 65, 67, 69, 73, 77, 85, 87, 88, 89, 90, 92, 94, 101, 102, 103, 104, 105, 107, 109], #[0, 2, 0, 0, 0, 0, 0, 0, 256, 34359738880, 0, 0, 4096, 67117056, 0, 0, 65536, 0, 67371008, 0, 0, 40566057149113513659245529137152, 0, 0, 0, 100663296, 67108864, 0, 0, 536870912, 0, 36507222016, 0, 0, 51539607552, 34359738368, 0, 0, 649056914810829202007570757189632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 0, 45636814292559012053877266580480, 0, 659198429097775539028780487032832, 0, 60849085723227548631099257651200, 0, 40566057149113513659245527040000, 0, 0, 0, 811321143428533905817195652317184, 0, 0, 0, 649056914810829202007295879282688, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 0, 45636814292559012053877266580480, 659198429097775539028780487032832, 60849085723227548631099257651200, 40566057149113513659245527040000, 0, 811321143428533905817195652317184, 0, 649056914810829202007295879282688, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 45636814292559012053877266580480, 659198429097775539028780487032832, 60849085723227548631099257651200, 40566057149113513659245527040000, 0, 811321143428533905817195652317184, 0, 649056914810829202007295879282688, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness024
