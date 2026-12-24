module

public import ThirteenOneBeatCoreMarkedNormalForm
public import FiniteTopologyBeatDescriptorEnumeration

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

theorem actual_eight_seven_oneBeat_source_has_finite_coordinates (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ r ∈ Normalized.validLayouts 8,
      ∃ desc ∈ beatInsertionDescriptors 12 r,
        ∃ ord : StrictOrder 13 (appendDownUp 12 r desc),
          ∃ labels : CategoryOrder ord ≃o M.Point, ∃ mark : Fin 12,
            labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = point ∧
            BeatDominatedBy (labels (Fin.last 12)) (labels mark.castSucc) := by
  obtain ⟨r,listed,ord,coreLabels,mark,pin,anchor⟩ :=
    actual_eight_seven_oneBeat_source_regrows_at_mark M size profile irreducible point beat core
  let encoded := encodePinnedDownUp ord point coreLabels
  have descriptor := encoded.mem_beatInsertionDescriptors beat
  have oldMark := (encoded.old mark).trans pin
  refine ⟨r,listed,encoded.descriptor,descriptor,encoded.order,encoded.iso,mark,oldMark,encoded.last,?_⟩
  rw [encoded.last,encoded.old]
  exact anchor

#print axioms actual_eight_seven_oneBeat_source_has_finite_coordinates

end ThirteenNoBeatLayout.OneBeatCore
