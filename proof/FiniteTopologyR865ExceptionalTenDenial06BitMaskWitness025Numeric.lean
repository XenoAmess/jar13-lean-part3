module

public import FiniteTopologyR865ExceptionalTenDenial06BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness025

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 113 30 := ⟨[3, 15, 22, 25], [1, 2, 8, 9, 10, 12, 13, 16, 18, 21, 22, 25, 42, 44, 45, 47, 49, 51, 52, 61, 62, 63, 64, 65, 67, 71, 79, 80, 81, 82, 85, 88, 89, 91, 101, 103, 104, 106], #[0, 2, 3901947592241370868152037611144452, 0, 0, 0, 0, 0, 256, 4194816, 2601298421826928495388935938114816, 0, 4096, 4503599627378688, 0, 0, 65536, 0, 4456448, 0, 0, 6291456, 4194304, 0, 0, 81132114301768802180643438985216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 4521191813414912, 3894341495211835765757251233513472, 0, 2596227664683482996994304198574080, 0, 2596227664683482996994304198574080, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 2535339886089604000154638090244, 3901947592241370868006902076277764, 2601298421826928495248198449759232, 2601298421826928495248198449759232, 91273628588715139202128013180928, 0, 101415142875882837152497136041984, 0, 0, 0, 81132114301768802180643405430784, 0, 0, 0, 0, 0, 0, 0, 3894341495211835765612115698647040, 3894341495211835765612115698647040, 2596227664683482996853566710218752, 2596227664683482996853566710218752, 0, 0, 114091997048918778174136415506436, 0, 0, 91273628588715139202128046739456, 101415142875882837152497169661952, 0, 81132114301768802180643438985216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114091997048918778174136381882372, 0, 91273628588715139202128013180928, 101415142875882837152497136041984, 0, 81132114301768802180643405430784, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial06.BitMaskWitness025
