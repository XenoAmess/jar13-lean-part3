module

public import FiniteTopologyR865ExceptionalTenDenial30BitMaskCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness007

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


open BitMaskTables

def entry : PackedCoordinateWitness 131 31 := ⟨[8, 13, 21, 27], [1, 3, 8, 9, 11, 12, 13, 15, 29, 31, 38, 39, 42, 44, 46, 47, 48, 51, 54, 73, 74, 76, 77, 80, 81, 82, 85, 86, 93, 94, 97, 101, 102, 105, 119, 122, 123, 126], #[0, 2, 0, 8, 0, 0, 0, 0, 256, 281474976711168, 0, 85070632300006792252145635618654783488, 4096, 340365605949763726252944873425100349440, 0, 18014398509514752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512548742081793842079014105390344318978, 0, 341700026876309867209657294666046906370, 0, 0, 0, 0, 0, 0, 510548408924645589379417310137650524160, 340365605949763726252944873425100349440, 0, 0, 4398046511104, 0, 299067162755072, 0, 18084767253659648, 422212465065984, 281474976710656, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664614156387478035941212590645968896, 341700026876309867207207336468757348352, 0, 90387546818757216767904737844820705280, 95704461337507641283663840070986629120, 0, 0, 85070632300006792252145635618654781440, 510548408924645589375958545623829970944, 340365605949763726250639030415886647296, 0, 0, 512548742081793842075375196891428945920, 341700026876309867207207336468757348352, 0, 0, 0, 0, 0, 0, 510548408924645589375958545623829970944, 340365605949763726250639030415886647296, 0, 0, 101685990012645543835364154887798524168, 0, 0, 0, 90387546818757216767904737844820707336, 95704461337507641283663840070986631424, 0, 0, 85070632300006792252145635618654783488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101685990012645543835364154887798521856, 0, 0, 90387546818757216767904737844820705280, 95704461337507641283663840070986629120, 0, 0, 85070632300006792252145635618654781440, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[7]? = some (.coordinate entry) := rfl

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

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial30.BitMaskWitness007
