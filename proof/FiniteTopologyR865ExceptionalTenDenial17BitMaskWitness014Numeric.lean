module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness014

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[8, 15, 16, 23], [2, 3, 8, 10, 11, 12, 14, 15, 29, 32, 33, 34, 37, 38, 40, 42, 45, 46, 47, 49, 51, 54, 55, 56, 57, 58, 59, 60, 67, 69, 70, 72, 73, 74, 76, 77, 79, 81, 82, 84, 97, 99, 100, 102], #[0, 0, 4, 8, 0, 0, 0, 0, 324259173170675968, 0, 170005842464603522466816, 10799977465752446781302762423250323456, 4096, 0, 1099511644160, 5070621743726049454452117635072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 1103806595072, 10654593153713471606406871841939390464, 13292279957849165369865937292860850176, 0, 0, 10633823966279332295892749848032575488, 1374389534720, 0, 1099511627776, 0, 4398046511104, 0, 0, 170005193981441553203200, 5704427701027050391502418083840, 255007790778648283316224, 0, 170005193946257181114368, 0, 6338253001141167273681839194112, 0, 0, 5070602400912935620385322303488, 324259173170675968, 170005842464603522466816, 10799977465752446781302762423250323456, 324259173170675968, 170005842464603522466816, 10799977465752446781302762423250323456, 0, 0, 0, 0, 0, 0, 13292279957849165369865937292860850176, 0, 10633823966279332295892749848032575488, 13292279957849165369865937292860850176, 0, 10633823966279332295892749848032575488, 255007790778648283316224, 170005193946257181114368, 0, 255007790778648283316224, 170005193946257181114368, 0, 7130561827114752053540500312072, 0, 5704449461691803454827562827784, 6338277179657559566265333354496, 0, 5070621743726049454452117635072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7130534626283810724384069386240, 0, 5704427701027050391502418083840, 6338253001141167273681839194112, 0, 5070602400912935620385322303488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[14]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness014
