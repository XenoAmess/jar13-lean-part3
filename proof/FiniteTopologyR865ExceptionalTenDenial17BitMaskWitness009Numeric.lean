module

public import FiniteTopologyR865ExceptionalTenDenial17BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness009

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 133 32 := ⟨[4, 5, 14, 20], [1, 2, 8, 9, 10, 12, 13, 14, 16, 18, 19, 21, 22, 25, 27, 29, 31, 32, 34, 36, 38, 39, 55, 56, 58, 59, 67, 68, 70, 71, 79, 80, 82, 83, 91, 92, 94, 95], #[0, 2, 4, 0, 0, 0, 0, 0, 256, 4194816, 2361759702255845508096, 0, 4096, 39623752663689086379925446656, 134234112, 0, 65536, 0, 4456448, 134742016, 0, 6291456, 4194304, 0, 0, 167772160, 0, 134217728, 0, 536870912, 0, 44565841414273690448271769600, 2656331146687189876736, 0, 3541774862238133256192, 0, 2361183241503542083584, 0, 59421121885698254019791683584, 39614081257132169346527789056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3985469497531506361604, 2656979665033531229188, 0, 3542639553366588392704, 2361759702255845508096, 0, 0, 0, 0, 0, 0, 0, 3984496720011994333184, 2656331146687189876736, 0, 3541774862238133256192, 2361183241503542083584, 0, 0, 0, 0, 0, 0, 0, 66865082619975333165729329154, 44576721746650222110844133378, 0, 59435628995533629569888169984, 39623752663689086379925446656, 0, 0, 0, 0, 0, 0, 0, 66848762121410535671870783488, 44565841414273690448271769600, 0, 59421121885698254019791683584, 39614081257132169346527789056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[9]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17.BitMaskWitness009
