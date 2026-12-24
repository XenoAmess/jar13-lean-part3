module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness008

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[9, 16, 21, 28], [2, 3, 8, 11, 12, 14, 15, 29, 32, 33, 34, 37, 38, 40, 42, 46, 47, 51, 54, 61, 62, 63, 65, 66, 73, 74, 77, 78, 79, 81, 85, 87, 95, 96, 101, 102, 110, 111], #[0, 0, 823997997601569846839110312939524, 8, 0, 0, 0, 0, 256, 0, 0, 137438955520, 4096, 0, 659198429097775539029055364943872, 18014398509514752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 811321143428533905817471067095040, 146028888064, 154618822656, 0, 0, 137438953472, 649056914810829202007570757189632, 0, 649056914810829202007570757189632, 0, 4398046511104, 0, 0, 0, 18084767253659648, 2596227664683482996994304198574080, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 823997997601569846838834898157572, 2601298421826928495248198449759232, 0, 659198429097775539028780487032832, 659198429097775539028780487032832, 0, 0, 0, 0, 0, 0, 811321143428533905817195652317184, 811321143428533905817195652317184, 0, 0, 649056914810829202007295879282688, 649056914810829202007295879282688, 3894341495211835765612115698647040, 0, 2596227664683482996853566710218752, 0, 0, 0, 3901947592241370868152037611144452, 0, 2601298421826928495388935938114816, 0, 0, 0, 0, 0, 0, 0, 3894341495211835765757251233513472, 2596227664683482996994304198574080, 0, 0, 0, 0, 3901947592241370868006902076277764, 2601298421826928495248198449759232, 0, 0, 0, 0, 0, 0, 0, 3894341495211835765612115698647040, 2596227664683482996853566710218752, 0]⟩

theorem originalAddress : certificate.witnesses[8]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness008
