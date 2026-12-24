module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness011

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[10, 11, 23, 25], [1, 3, 8, 9, 11, 12, 13, 15, 29, 33, 38, 41, 42, 44, 46, 47, 50, 51, 52, 73, 74, 76, 77, 78, 81, 84, 85, 88, 93, 96, 97, 99, 102, 103, 119, 120, 123, 124], #[0, 2, 0, 8, 0, 0, 0, 0, 256, 21267658075001698063036408904663695872, 0, 1125899906844672, 4096, 4503599627378688, 0, 1361462423799054905011779493700401397760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1537648822710723443707985989388485038088, 0, 0, 0, 1366800107505239468838629178664187625480, 0, 0, 0, 0, 1531645226773936768138251930412951572480, 0, 0, 1361462423799054905011779493700401397760, 4398046511104, 0, 4521191813414912, 0, 1196268651020288, 1266637395197952, 0, 0, 1125899906842624, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 22596886704689304191976184461205176320, 0, 1366800107505239468828829345875029393408, 31901487112502547094554613356995543040, 21267658075001698063036408904663695360, 0, 0, 1531645226773936768127875636871489912832, 0, 0, 1361462423799054905002556121663546589184, 1537648822710723443696997206297700990976, 0, 0, 1366800107505239468828829345875029393408, 0, 0, 0, 0, 1531645226773936768127875636871489912832, 0, 0, 1361462423799054905002556121663546589184, 33895329898577631259435601504182993666, 0, 22596886704689304191976184461205176834, 0, 0, 31901487112502547094554613356995543808, 21267658075001698063036408904663695872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33895329898577631259435601504182992896, 22596886704689304191976184461205176320, 0, 0, 31901487112502547094554613356995543040, 21267658075001698063036408904663695360, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness011
