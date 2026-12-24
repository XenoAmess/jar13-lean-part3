module

public import FiniteTopologyR865OrdinaryFour336FloorRecord

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336

universe u v

/-- Join adjacent aligned slices without repeating the row checks. -/
theorem append_aligned_four_floor_slices
    {whole : List Rows} {front rest : List FourFloorRecord.{u,v}} {offset width : Nat}
    (initial : front.map (·.rows) = (whole.drop offset).take width)
    (remaining : rest.map (·.rows) = whole.drop (offset + width)) :
    (front ++ rest).map (·.rows) = whole.drop offset := by
  rw [List.map_append, initial, remaining]
  calc
    (whole.drop offset).take width ++ whole.drop (offset + width) =
        (whole.drop offset).take width ++ (whole.drop offset).drop width := by
      rw [List.drop_drop]
    _ = whole.drop offset := List.take_append_drop width (whole.drop offset)

theorem align_four_floor_final_slice
    {whole : List Rows} {records : List FourFloorRecord.{u,v}} {offset width : Nat}
    (fixed : records.map (·.rows) = (whole.drop offset).take width)
    (size : whole.length ≤ offset + width) :
    records.map (·.rows) = whole.drop offset := by
  rw [fixed]
  apply List.take_of_length_le
  rw [List.length_drop]
  omega

#print axioms append_aligned_four_floor_slices
#print axioms align_four_floor_final_slice

end FiniteTopology.HighTarget.Shape336
