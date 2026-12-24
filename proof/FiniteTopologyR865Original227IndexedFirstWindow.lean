module

public import FiniteTopologyR865OriginalTwoBeatRowsIndexedPrefiltered
public import FiniteTopologyR865OriginalThirteenSevenTwo227Inputs

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionMaskedBeat

def original227IndexedFirstCheck (r : Rows) (first : Fin 11 × DownUpDescriptor) : Bool :=
  let middle := appendDownUp 11 r first.2
  let lower := lowerMasks 12 middle
  let weak := maskedWeak (upperMasks 12 middle) lower first.1.castSucc
  (cachedBeatAttachments 12 middle).all
    (attachmentPairCheckIndexedPrefiltered 11 4 middle lower first.1 weak)

theorem original227IndexedCheck_eq (r : Rows) :
    twoBeatRowsCheckIndexedPrefilteredValid 11 4 r =
      (cachedBeatAttachments 11 r).all (original227IndexedFirstCheck r) := rfl

def original227IndexedFirstWindow (row start count : Nat) : Bool :=
  let r := original227OrderedRows.getD row []
  (((cachedBeatAttachments 11 r).drop start).take count).all (original227IndexedFirstCheck r)

#print axioms original227IndexedCheck_eq

end FiniteTopology.WeakDeletionAddSixTwoBeat
