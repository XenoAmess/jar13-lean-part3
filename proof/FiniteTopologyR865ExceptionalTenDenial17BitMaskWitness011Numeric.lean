module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness011

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[11, 17, 19, 24], [2, 3, 8, 11, 12, 14, 15, 16, 19, 20, 25, 28, 42, 45, 46, 47, 50, 51, 53, 55, 56, 57, 58, 60, 61, 62, 73, 75, 76, 78, 79, 81, 82, 84, 85, 87, 88, 90, 103, 105, 107, 109, 115, 116, 118, 119], #[0, 0, 4, 8, 0, 0, 0, 0, 425014606095538108500232, 0, 0, 340011684999575789111304, 4096, 0, 9007199254757376, 1257282852399214341962891264, 65536, 0, 0, 665263034999774831410644008036728832, 1392682544196052809530998784, 0, 0, 0, 0, 1547425049106725343925895168, 0, 0, 1237940039285380275167559680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 0, 9042383626829824, 340010387962883106406400, 425012984799672255119360, 0, 0, 340010387962883106406400, 11258999068426240, 0, 9007199254740992, 0, 324259173170675968, 747690747629015220662083983603926016, 340011684929207044933632, 425014606020771317811456, 0, 340011684929207044933632, 996920996838686966935616543990480896, 664613997892457977957077695995052032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 425012984724905464430592, 0, 340010387892514362228736, 425012984724905464430592, 0, 340010387892514362228736, 1768054011186395168310923272, 0, 1414443208949116134675742728, 1571603565499017927420055552, 0, 1257282852399214341962891264, 1740853180245066011879997440, 0, 1392682544196052809530998784, 1547425049106725343925895168, 0, 1237940039285380275167559680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1122398123851678026986143733584037124, 0, 748380349555539377456498190148174852, 0, 997732293222833033752574434042511360, 0, 665263034999774831410644008036728832, 0, 0, 0, 0, 0, 1121536121443522830993125975403791616, 747690747629015220662083983603926016, 0, 996920996838686966935616543990480896, 664613997892457977957077695995052032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 133) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 133).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness011
