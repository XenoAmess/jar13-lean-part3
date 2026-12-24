module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness004

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[7, 8, 16, 22], [1, 2, 8, 9, 10, 12, 13, 14, 29, 31, 32, 34, 35, 38, 40, 42, 44, 45, 47, 49, 51, 52, 55, 56, 58, 59, 73, 74, 76, 77, 79, 80, 82, 83, 97, 98, 100, 101], #[0, 2, 4, 0, 0, 0, 0, 0, 256, 34359738880, 151116304475530903684096, 0, 4096, 2535310871863020223626431438848, 1099511644160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 36507222016, 1103806595072, 0, 51539607552, 34359738368, 0, 0, 1374389534720, 0, 1099511627776, 0, 4398046511104, 0, 2852213850513520674559395627008, 170005193981441553203200, 0, 226673591881430412034048, 0, 151115728014778600259584, 0, 3802951800684694959889550671872, 2535301200456463306593033781248, 0, 0, 255008763595750213944580, 170005842499787894555652, 0, 226674456572558867170560, 151116304475530903684096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255007790818230701916160, 170005193981441553203200, 0, 226673591881430412034048, 151115728014778600259584, 0, 4278337096268845804934905475074, 2852224730845897206221967990786, 0, 3802966307794530335439647158272, 2535310871863020223626431438848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4278320775770281007441046929408, 2852213850513520674559395627008, 0, 3802951800684694959889550671872, 2535301200456463306593033781248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness004
