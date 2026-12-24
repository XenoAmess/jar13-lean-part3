module

public import FiniteTopologyR865Original227ThresholdTransport

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionMaskedBeat

def original227IndexedSeconds (r : Rows) (first : Fin 11 × DownUpDescriptor) :
    List (Fin 12 × DownUpDescriptor) :=
  cachedBeatAttachments 12 (appendDownUp 11 r first.2)

def original227CheckSecondAt (q : Nat) (r : Rows) (first : Fin 11 × DownUpDescriptor)
    (second : Fin 12 × DownUpDescriptor) : Bool :=
  let middle := appendDownUp 11 r first.2
  let lower := lowerMasks 12 middle
  let weak := maskedWeak (upperMasks 12 middle) lower first.1.castSucc
  attachmentPairCheckIndexedPrefiltered 11 q middle lower first.1 weak second

theorem original227_first_check_eq_all_seconds (q : Nat) (r : Rows)
    (first : Fin 11 × DownUpDescriptor) :
    original227FirstCheckAt q r first =
      (original227IndexedSeconds r first).all (original227CheckSecondAt q r first) := rfl

def original227IndexedSecondWindowAt (q row first start count : Nat) : Bool :=
  let r := original227OrderedRows.getD row []
  match (cachedBeatAttachments 11 r)[first]? with
  | none => false
  | some attached =>
    (((original227IndexedSeconds r attached).drop start).take count).all
      (original227CheckSecondAt q r attached)

theorem original227_second_window_of_lookup {q row first start count : Nat}
    {attachment : Fin 11 × DownUpDescriptor}
    (found : (cachedBeatAttachments 11 (original227OrderedRows.getD row []))[first]? = some attachment) :
    original227IndexedSecondWindowAt q row first start count =
      (((original227IndexedSeconds (original227OrderedRows.getD row []) attachment).drop start).take count).all
        (original227CheckSecondAt q (original227OrderedRows.getD row []) attachment) := by
  simp only [original227IndexedSecondWindowAt, found]

#print axioms original227_first_check_eq_all_seconds
#print axioms original227_second_window_of_lookup

end FiniteTopology.WeakDeletionAddSixTwoBeat
