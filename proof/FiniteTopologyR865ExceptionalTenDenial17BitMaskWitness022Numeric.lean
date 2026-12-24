module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness022

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[5, 13, 16, 23], [2, 3, 8, 10, 11, 12, 14, 15, 16, 19, 20, 21, 24, 25, 27, 42, 45, 46, 47, 49, 51, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 73, 74, 76, 77, 79, 81, 82, 84, 97, 99, 100, 102], #[0, 0, 4, 8, 0, 0, 0, 0, 324259173170675968, 0, 170005842464603522466816, 1495381495258030441324167967207852032, 4096, 0, 134234112, 5070621743726049454452117635072, 65536, 0, 0, 134742016, 1330526069999549662821288016073457664, 1661534994731144944892694239985532928, 0, 0, 1329227995784915955914155391990104064, 167772160, 0, 134217728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 0, 170005193981441553203200, 5704427701027050391502418083840, 255007790778648283316224, 0, 170005193946257181114368, 0, 6338253001141167273681839194112, 0, 0, 5070602400912935620385322303488, 324259173170675968, 170005842464603522466816, 1495381495258030441324167967207852032, 324259173170675968, 170005842464603522466816, 1495381495258030441324167967207852032, 1661534994731144944892694239985532928, 0, 1329227995784915955914155391990104064, 1661534994731144944892694239985532928, 0, 1329227995784915955914155391990104064, 0, 0, 0, 0, 0, 0, 255007790778648283316224, 170005193946257181114368, 0, 255007790778648283316224, 170005193946257181114368, 0, 7130561827114752053540500312072, 0, 5704449461691803454827562827784, 6338277179657559566265333354496, 0, 5070621743726049454452117635072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7130534626283810724384069386240, 0, 5704427701027050391502418083840, 6338253001141167273681839194112, 0, 5070602400912935620385322303488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness022
