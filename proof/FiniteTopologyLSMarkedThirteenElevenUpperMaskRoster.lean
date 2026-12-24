module

public import FiniteTopologyLSMarkedThirteenElevenUpperPackedMasks
public import FiniteTopologyLSMarkedIndexedRosterBounds

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology StrictLinkRoster ThirteenDualOneOutsider

def checkPackedMaskRosterSlot (offset : Nat) (roster : ExtensionBucketRoster)
    (expected : Array (List Nat)) (slot : Nat) : Bool :=
  match roster.get? (offset+slot) with
  | none => true
  | some rows =>
    match expected[slot]? with
    | none => false
    | some masks => elevenUpperAttachmentMasks rows == masks

def checkPackedMaskRosterBatch (slots offset : Nat) (roster : ExtensionBucketRoster)
    (expected : Array (List Nat)) : Bool :=
  (List.range slots).all (checkPackedMaskRosterSlot offset roster expected)

theorem located_masks_of_packed_roster_batches {roster : ExtensionBucketRoster}
    {slots count : Nat} {masks : Nat → Array (List Nat)}
    (rosterPositive : 0 < roster.width) (slotsPositive : 0 < slots)
    (uniform : ∀ i, (roster.part i).size ≤ roster.width)
    (enough : roster.count*roster.width ≤ count*slots)
    (checked : ∀ batch < count, checkPackedMaskRosterBatch slots (batch*slots) roster (masks batch) = true)
    {r : Rows} (present : r ∈ roster.represented) :
    ∃ index < roster.count*roster.width, roster.get? index = some r ∧
        (masks (index/slots))[index%slots]? = some (elevenUpperAttachmentMasks r) := by
  obtain ⟨index,bound,location⟩ := roster.get_of_mem rosterPositive uniform present
  have batch : index/slots < count := (Nat.div_lt_iff_lt_mul slotsPositive).mpr (bound.trans_le enough)
  have rest : index%slots < slots := Nat.mod_lt index slotsPositive
  have known := List.all_eq_true.mp (checked (index/slots) batch) (index%slots) (List.mem_range.mpr rest)
  have recovered : index/slots*slots+index%slots = index := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod index slots
  unfold checkPackedMaskRosterSlot at known
  rw [recovered,location] at known
  refine ⟨index,bound,location,?_⟩
  cases served : (masks (index/slots))[index%slots]? with
  | none => simp [served] at known
  | some data =>
    rw [served] at known
    exact congrArg some (beq_iff_eq.mp known).symm

/-- Pass from a genuine thirteen-point model to a row and one explicitly
checked mask at that row's roster location. -/
theorem actual_eleven_upper_among_precomputed_masks {roster : ExtensionBucketRoster}
    (coverage : CoversElevenUpperLinks 11 roster.represented)
    {slots count : Nat} {masks : Nat → Array (List Nat)}
    (rosterPositive : 0 < roster.width) (slotsPositive : 0 < slots)
    (uniform : ∀ i, (roster.part i).size ≤ roster.width)
    (enough : roster.count*roster.width ≤ count*slots)
    (checked : ∀ batch < count, checkPackedMaskRosterBatch slots (batch*slots) roster (masks batch) = true)
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ index < roster.count*roster.width, ∃ r up, roster.get? index = some r ∧
      (∃ listed, (masks (index/slots))[index%slots]? = some listed ∧ up ∈ listed) ∧
        ∃ encoded : StrictOrder 13 (rows 0 11 [] r 0 up),
          MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M := by
  obtain ⟨r,represented,up,pick,encoded,related⟩ :=
    actual_eleven_upper_among_packed_masks coverage M size actual irred empty one
  obtain ⟨index,bound,location,known⟩ :=
    located_masks_of_packed_roster_batches rosterPositive slotsPositive uniform enough checked represented
  exact ⟨index,bound,r,up,location,⟨_,known,pick⟩,encoded,related⟩

#print axioms located_masks_of_packed_roster_batches
#print axioms actual_eleven_upper_among_precomputed_masks

end FiniteTopology.MarkedOrder.ThirteenOneSide
