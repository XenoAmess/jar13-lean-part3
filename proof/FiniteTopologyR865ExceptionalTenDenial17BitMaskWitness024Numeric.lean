module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness024

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[10, 13, 23, 28], [1, 3, 8, 9, 11, 12, 15, 16, 18, 20, 21, 24, 42, 44, 46, 47, 48, 51, 54, 55, 57, 58, 60, 61, 63, 64, 66, 79, 80, 81, 82, 84, 85, 86, 97, 99, 100, 102, 103, 104, 107, 108, 124, 125, 127, 128], #[0, 2, 0, 8, 0, 0, 0, 0, 256, 281474976711168, 0, 74939897799461832704, 7130561827114752053540500312072, 0, 0, 5704449461691803454827562827784, 65536, 0, 340282691440188463162199416992486916096, 0, 83010348331710808064, 92233720368566632448, 0, 0, 73786976294854983680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 299067162755072, 0, 5704427701027050391502418083840, 422212465065984, 281474976710656, 0, 0, 7130534626283810724384069386240, 0, 0, 5704427701027050391502418083840, 105384231280489597192, 0, 84307385024393512968, 93674872249325193472, 0, 74939897799461832704, 103762935414636216320, 0, 83010348331710808064, 92233720368566632448, 0, 73786976294854983680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5440166188265831286181888, 382817662786762993000770991428009467904, 5704449461691803384458818650112, 7130561827114751978773709623296, 0, 5704449461691803384458818650112, 510423550382452207103208950754699116544, 340282366921634804735472633836466077696, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7130534626283810649617278697472, 0, 5704427701027050321133673906176, 7130534626283810649617278697472, 0, 5704427701027050321133673906176, 574227011381589382618752297796922322946, 382818007587726255079168198531281592322, 0, 0, 510424037160282694743299125488730308608, 340282691440188463162199416992486916096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 574226494180144489501156487142014201856, 382817662786762993000770991428009467904, 0, 510423550382452207103208950754699116544, 340282366921634804735472633836466077696, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness024
