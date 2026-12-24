module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness021

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[7, 17, 21, 22], [1, 3, 8, 9, 11, 12, 13, 15, 29, 31, 33, 34, 35, 38, 41, 42, 44, 46, 47, 50, 51, 52, 55, 57, 58, 60, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 91, 93, 94, 96, 97, 98, 100, 101], #[0, 2, 0, 8, 0, 0, 0, 0, 256, 34359738880, 0, 302232608951061807368192, 5440166188265831286181888, 2852224730845897188629781946368, 0, 5529588462554403474773137816083138379776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 36507222016, 0, 5444538640011581237553055222893958397952, 51539607552, 34359738368, 0, 0, 6805647338530183872803176375850186571776, 0, 0, 5444517870824147098242541100900051582976, 4398046511104, 0, 2852213850513520674559395627008, 0, 340010387962883106406400, 377789319896209012293632, 0, 0, 302231456029557200519168, 4278320775770280985450814373888, 2852213850513520656967209582592, 0, 0, 425014606095538108500232, 0, 340011684999575789111304, 377790761048089770854656, 0, 302232608951061807368192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 425012984799672255119360, 0, 340010387962883106406400, 377789319896209012293632, 0, 302231456029557200519168, 5440166188265831286181888, 2852224730845897188629781946368, 5529588462554403474773137816083138379776, 5440166188265831286181888, 2852224730845897188629781946368, 5529588462554403474773137816083138379776, 0, 0, 0, 0, 0, 0, 6805647338530183872803176375850186571776, 0, 5444517870824147098242541100900051582976, 6805647338530183872803176375850186571776, 0, 5444517870824147098242541100900051582976, 4278320775770280985450814373888, 2852213850513520656967209582592, 0, 4278320775770280985450814373888, 2852213850513520656967209582592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness021
