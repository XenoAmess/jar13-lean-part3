module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness006

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[4, 16, 22, 25], [2, 3, 8, 10, 11, 12, 15, 16, 20, 21, 24, 25, 42, 45, 46, 47, 49, 51, 54, 61, 62, 63, 64, 65, 67, 71, 79, 80, 81, 82, 85, 88, 89, 91, 101, 103, 104, 106], #[0, 0, 3901947592241370868152037611144452, 8, 0, 0, 0, 0, 256, 0, 2601298421826928495388935938114816, 16779264, 4096, 0, 0, 18014398509514752, 65536, 0, 0, 0, 17825792, 18874368, 0, 0, 16777216, 81132114301768802180643438985216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 0, 3894341495211835765757251233513472, 18084767253659648, 2596227664683482996994304198574080, 0, 2596227664683482996994304198574080, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 3901947592241370868006902076277764, 2601298421826928495248198449759232, 2601298421826928495248198449759232, 91273628588715139202128013180928, 0, 101415142875882837152497136041984, 0, 0, 0, 81132114301768802180643405430784, 0, 0, 0, 0, 0, 0, 0, 3894341495211835765612115698647040, 3894341495211835765612115698647040, 2596227664683482996853566710218752, 2596227664683482996853566710218752, 0, 0, 114091997048918778174136415506436, 0, 0, 91273628588715139202128046739456, 101415142875882837152497169661952, 0, 81132114301768802180643438985216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114091997048918778174136381882372, 0, 91273628588715139202128013180928, 101415142875882837152497136041984, 0, 81132114301768802180643405430784, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness006
