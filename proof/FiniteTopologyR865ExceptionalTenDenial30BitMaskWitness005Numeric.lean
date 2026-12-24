module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness005

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[9, 11, 18, 29], [1, 2, 8, 9, 10, 12, 13, 14, 29, 31, 34, 35, 42, 44, 45, 47, 49, 51, 52, 73, 74, 75, 77, 78, 81, 83, 85, 86, 89, 90, 97, 100, 106, 108, 119, 121, 127, 129], #[0, 2, 4, 0, 0, 0, 0, 0, 256, 21267658075001698063036408904663695872, 562949953422336, 0, 4096, 4503599627378688, 680731211899527452505889746850200698880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33895329898577631259435601504182993666, 0, 22596886704689304191976184461205176834, 0, 0, 31901487112502547094554613356995543808, 21267658075001698063036408904663695872, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 4521191813414912, 598134325510144, 0, 703687441776640, 0, 562949953421312, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 22596886704689304191976184461205176320, 683400053752619734414414672937514696704, 0, 31901487112502547094554613356995543040, 21267658075001698063036408904663695360, 0, 0, 850914014874409315626597576039716618240, 0, 680731211899527452501278060831773294592, 0, 33895329898577631259435601504182992896, 22596886704689304191976184461205176320, 0, 0, 31901487112502547094554613356995543040, 21267658075001698063036408904663695360, 0, 0, 0, 0, 0, 0, 854248768958103709288671400056391225348, 0, 0, 683400053752619734419314589332093812740, 0, 0, 0, 0, 0, 850914014874409315632362183562750873600, 0, 680731211899527452505889746850200698880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 854248768958103709282582533360186294272, 0, 683400053752619734414414672937514696704, 0, 0, 0, 0, 0, 850914014874409315626597576039716618240, 0, 680731211899527452501278060831773294592, 0]⟩

theorem originalAddress : certificate.witnesses[5]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness005
