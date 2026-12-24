module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness012

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[11, 14, 17, 21], [2, 3, 8, 10, 11, 12, 14, 15, 29, 32, 33, 34, 36, 38, 41, 42, 45, 46, 47, 50, 51, 53, 55, 56, 57, 58, 59, 60, 67, 68, 70, 71, 73, 75, 76, 78, 79, 81, 82, 84, 91, 93, 94, 96], #[0, 0, 4, 8, 0, 0, 0, 0, 324259173170675968, 0, 5399988732876223390651381211625161728, 340011684929207044933632, 4096, 0, 9007199254757376, 79247505327378173859362537472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 5327296576856735803203435920969695232, 89131682828547382000350134272, 7975367974709499221919562368844562432, 0, 5316911983139666147946374924016287744, 0, 99035203142830424465831100416, 0, 0, 79228162514264339792567205888, 4398046511104, 0, 0, 9042383626829824, 340010387962883106406400, 425012984724905464430592, 0, 0, 340010387892514362228736, 11258999068426240, 0, 9007199254740992, 0, 324259173170675968, 5399988732876223390651381211625161728, 340011684929207044933632, 324259173170675968, 5399988732876223390651381211625161728, 340011684929207044933632, 0, 0, 0, 0, 0, 0, 7975367974709499221919562368844562432, 5316911983139666147946374924016287744, 0, 7975367974709499221919562368844562432, 5316911983139666147946374924016287744, 0, 425012984724905464430592, 0, 340010387892514362228736, 425012984724905464430592, 0, 340010387892514362228736, 111441804366625556380380073992, 0, 89153443493300445325494878216, 99059381659222717049325260800, 0, 79247505327378173859362537472, 0, 0, 0, 0, 0, 0, 111414603535684227223949148160, 0, 89131682828547382000350134272, 99035203142830424465831100416, 0, 79228162514264339792567205888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness012
