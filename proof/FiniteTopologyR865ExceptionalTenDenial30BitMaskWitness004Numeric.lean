module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness004

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[10, 12, 23, 26], [2, 3, 8, 10, 11, 12, 14, 15, 29, 33, 38, 41, 42, 45, 46, 47, 50, 51, 53, 73, 75, 76, 77, 79, 81, 84, 85, 88, 93, 96, 97, 100, 102, 104, 119, 121, 123, 125], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 42535316150003396126072817809327391744, 1125899906844672, 4096, 0, 9007199254757376, 1361462423799054905011779493700401397760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1537648822710723443707985989388485038088, 0, 0, 0, 1366800107505239468838629178664187625480, 0, 0, 0, 0, 1531645226773936768138251930412951572480, 0, 0, 1361462423799054905011779493700401397760, 4398046511104, 0, 0, 9042383626829824, 1196268651020288, 1266637395197952, 0, 0, 1125899906842624, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 0, 45193773409378608383952368922410352640, 1366800107505239468828829345875029393408, 53169145187504245157591022261659238400, 0, 42535316150003396126072817809327390720, 0, 1531645226773936768127875636871489912832, 0, 0, 1361462423799054905002556121663546589184, 1537648822710723443696997206297700990976, 0, 0, 1366800107505239468828829345875029393408, 0, 0, 0, 0, 1531645226773936768127875636871489912832, 0, 0, 1361462423799054905002556121663546589184, 56492216603266935451411785965388170500, 0, 0, 45193773409378608383952368922410353668, 0, 53169145187504245157591022261659239680, 0, 42535316150003396126072817809327391744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56492216603266935451411785965388169216, 0, 45193773409378608383952368922410352640, 0, 53169145187504245157591022261659238400, 0, 42535316150003396126072817809327390720, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 131) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 131).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness004
