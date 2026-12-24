module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness006

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[4, 17, 22, 29], [1, 3, 8, 9, 11, 12, 13, 16, 18, 20, 21, 22, 42, 44, 46, 47, 50, 51, 52, 55, 57, 58, 60, 73, 75, 76, 78, 79, 80, 81, 82, 83, 85, 87, 97, 98, 100, 101, 103, 106, 107, 110, 124, 126, 127, 129], #[0, 2, 0, 8, 0, 0, 0, 0, 256, 4194816, 0, 302232608951061807368192, 4278337096268845804934905475074, 2852224730845897206221967990786, 0, 0, 65536, 0, 4456448, 0, 680566031917484243177852400297149726720, 6291456, 4194304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 2852213850513520674559395627008, 0, 340010387962883106406400, 377789319896209012293632, 0, 0, 302231456029557200519168, 4278320775770281007441046929408, 2852213850513520674559395627008, 0, 0, 425014606095538108500232, 0, 340011684999575789111304, 377790761048089770854656, 0, 302232608951061807368192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 425012984799672255119360, 0, 340010387962883106406400, 377789319896209012293632, 0, 302231456029557200519168, 5440166188265831286181888, 2852224730845897188629781946368, 765635325573525986001541982856153169920, 4278337096268845782944672919552, 2852224730845897188629781946368, 0, 850705917304087011838681584591299411968, 0, 680564733843269609470945267673066373120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4278320775770280985450814373888, 2852213850513520656967209582592, 0, 4278320775770280985450814373888, 2852213850513520656967209582592, 0, 957045708571242161854714910534882398216, 0, 0, 765636704777379034315130811269241667592, 850707377637578474758952108793393119232, 0, 0, 680566031917484243177852400297149726720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 957044156966907482501927478570157903872, 0, 765635325573525986001541982856153169920, 850705917304087011838681584591299411968, 0, 680564733843269609470945267673066373120, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness006
