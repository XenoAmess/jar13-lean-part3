module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness007

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[6, 9, 18, 27], [2, 3, 8, 10, 11, 12, 15, 16, 19, 20, 21, 23, 25, 28, 29, 33, 34, 37, 38, 61, 62, 63, 64, 65, 67, 68, 69, 70, 73, 77, 85, 88, 92, 94, 101, 103, 107, 109], #[0, 0, 68455182752762651025885637444868, 8, 0, 0, 0, 0, 256, 0, 45636814292559012053877268677888, 137438955520, 4096, 0, 0, 268468224, 65536, 0, 0, 60849085723227548631099259813888, 269484032, 40566057149113513659245529137152, 0, 40566057149113513659245529137152, 0, 301989888, 0, 0, 268435456, 536870912, 0, 0, 0, 146028888064, 154618822656, 0, 0, 137438953472, 649056914810829202007570757189632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 68455182752762651025885635281924, 45636814292559012053877266580480, 45636814292559012053877266580480, 659198429097775539028780487032832, 0, 60849085723227548631099257651200, 60849085723227548631099257651200, 40566057149113513659245527040000, 40566057149113513659245527040000, 0, 0, 811321143428533905817195652317184, 0, 0, 0, 649056914810829202007295879282688, 0, 0, 0, 0, 0, 0, 0, 823997997601569846839110312939524, 0, 0, 659198429097775539029055364943872, 0, 0, 0, 811321143428533905817471067095040, 0, 649056914810829202007570757189632, 0, 0, 0, 0, 0, 0, 823997997601569846838834898157572, 0, 659198429097775539028780487032832, 0, 0, 0, 811321143428533905817195652317184, 0, 649056914810829202007295879282688, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[7]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness007
