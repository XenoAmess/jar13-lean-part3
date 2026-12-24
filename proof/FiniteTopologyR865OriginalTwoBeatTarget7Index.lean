module

public import FiniteTopologyR865OriginalTwoBeatRowsCheck
public import FiniteTopologyR865OriginalTwoBeatRawFloor7
public import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionMaskedBeat R490FloorChecks WeakDeletionAddSixTwoBeatRawFloor7

def originalTwoBeatTarget7Index : Std.HashSet Rows := Std.HashSet.ofList encodedTargetRows

theorem originalTwoBeatTarget7Index_eq (r : Rows) :
    originalTwoBeatTarget7Index.contains r = encodedTargetRows.contains r := by
  apply Bool.eq_iff_iff.mpr
  simp only [originalTwoBeatTarget7Index, Std.HashSet.contains_ofList, List.contains_iff_mem]

def markFloorOnOriginalTwoBeatIndex (n q : Nat) (r : Rows) (up down : Vector Nat (n+1))
    (x : Fin (n+1)) : Bool :=
  if maskedBeat up down (fullMask (n+1)) x || !maskedWeak up down x then true
  else
    branchFloorCheckFast n q (vertexDeletionRows r x) ||
      (let live := fastCoreAfterDeletion up down x
       let compressed := compressedRows r live
       branchFloorCheckFast compressed.length q compressed || originalTwoBeatTarget7Index.contains compressed)

theorem markFloorOnOriginalTwoBeatIndex_eq (n q : Nat) (r : Rows) (up down : Vector Nat (n+1))
    (x : Fin (n+1)) :
    markFloorOnOriginalTwoBeatIndex n q r up down x =
      markFloorCheckOnMasks n q encodedTargetRows r up down x := by
  simp only [markFloorOnOriginalTwoBeatIndex, markFloorCheckOnMasks, originalTwoBeatTarget7Index_eq]

def attachmentPairOnOriginalTwoBeatIndex (n q : Nat) (middle : Rows)
    (p : Fin n) (second : Fin (n+1) × DownUpDescriptor) : Bool :=
  let w := second.1
  let full := appendDownUp (n+1) middle second.2
  let up := upperMasks (n+2) full
  let down := lowerMasks (n+2) full
  let mark := markFloorOnOriginalTwoBeatIndex (n+1) q full up down
  mark p.castSucc.castSucc &&
    (if w.val < n ∧ w.val ≠ p.val then mark w.castSucc else true)

theorem attachmentPairOnOriginalTwoBeatIndex_eq (n q : Nat) (middle : Rows)
    (p : Fin n) (second : Fin (n+1) × DownUpDescriptor) :
    attachmentPairOnOriginalTwoBeatIndex n q middle p second =
      attachmentPairCheck n q encodedTargetRows middle p second := by
  simp only [attachmentPairOnOriginalTwoBeatIndex, attachmentPairCheck, markFloorOnOriginalTwoBeatIndex_eq]

#print axioms attachmentPairOnOriginalTwoBeatIndex_eq

end FiniteTopology.WeakDeletionAddSixTwoBeat
