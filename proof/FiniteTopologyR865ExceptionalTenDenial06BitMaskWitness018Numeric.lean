module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness018

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[8, 15, 21, 22], [1, 2, 8, 9, 10, 12, 13, 14, 29, 31, 32, 34, 35, 38, 40, 42, 44, 45, 47, 49, 51, 52, 61, 62, 63, 64, 65, 66, 73, 74, 77, 78, 79, 80, 81, 82], #[0, 2, 2535339886089604000154638090244, 0, 0, 0, 0, 0, 256, 34359738880, 2601298421826928495248198449759232, 0, 4096, 4503599627378688, 659198429097775539028780487032832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 36507222016, 811321143428533905817195652317184, 0, 51539607552, 34359738368, 0, 0, 649056914810829202007570757189632, 0, 649056914810829202007295879282688, 0, 4398046511104, 0, 4521191813414912, 3894341495211835765612115698647040, 0, 2596227664683482996994304198574080, 0, 2596227664683482996853566710218752, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 2535339886089604000154638090244, 2601298421826928495248198449759232, 2601298421826928495248198449759232, 659198429097775539028780487032832, 659198429097775539028780487032832, 0, 0, 0, 0, 0, 0, 811321143428533905817195652317184, 811321143428533905817195652317184, 0, 0, 649056914810829202007295879282688, 649056914810829202007295879282688, 3894341495211835765612115698647040, 3894341495211835765612115698647040, 2596227664683482996853566710218752, 2596227664683482996853566710218752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness018
