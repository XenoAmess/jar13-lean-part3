module

public import FiniteTopologyR865DeepSixRecoveredIndexAddressSound
public import FiniteTopologyR865DeepSixOriginalRelabelAssemblies

@[expose] public section

namespace FiniteTopology.ThirteenSingleLower
open Topology R490FloorChecks R865DeepSixThreshold
open R490FloorChecks.Light (RowBank)
open R865DeepSixThreshold.RecoveredRawIndex (lookup_sound_of_bucket_floors)

/-- The finite list and its lower bound travel together. An incorrect
routing hint can miss a row, but it cannot assert an unsupported bound. -/
structure ProvedRows where
  keys : List Rows
  lower : TargetFloorBank 4 keys

def onePart (entries : List OriginalRelabel)
    (low : TargetFloorBank 4 (entries.map OriginalRelabel.raw)) : ProvedRows :=
  ⟨entries.map OriginalRelabel.raw,low⟩

/-- A bad position produces an empty cell. Only a checked source can
contribute a key. -/
def ProvedRows.atSlot (part : ProvedRows) (i : Nat) : ProvedRows where
  keys := (part.keys[i]?).toList
  lower := by
    intro n b r order size hit cover
    have entry : part.keys[i]? = some r := by
      cases h : part.keys[i]? with
      | none => simp [h] at hit
      | some item =>
        have eq : r = item := by simpa only [h,Option.toList_some,List.mem_singleton] using hit
        exact congrArg some eq.symm
    exact part.lower order size (List.mem_of_getElem? entry) cover

def collected (cells : List ProvedRows) : ProvedRows where
  keys := (cells.map ProvedRows.keys).flatten
  lower := by
    intro n b r order size hit cover
    obtain ⟨rows,listed,found⟩ := List.mem_flatten.mp hit
    obtain ⟨part,_,rfl⟩ := List.mem_map.mp listed
    exact part.lower order size found cover

def indexed (buckets : List ProvedRows) : RowBank :=
  ⟨(buckets.map ProvedRows.keys).toArray⟩

theorem indexed_sound (buckets : List ProvedRows) :
    TargetLookupSound 4 (indexed buckets).contains := by
  apply lookup_sound_of_bucket_floors
  intro n b r order size hit cover
  apply (collected buckets).lower order size _ cover
  simpa [indexed,collected] using hit

#print axioms ProvedRows.atSlot
#print axioms collected
#print axioms indexed_sound

end FiniteTopology.ThirteenSingleLower
