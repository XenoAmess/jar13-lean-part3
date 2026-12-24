module

public import FiniteTopologyR865OriginalTwoBeatRowsCheck
public import FiniteTopologyR865OriginalAppendLowerCache

@[expose] public section

/-! Avoid retransposing every two-step extension. -/

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionMaskedBeat

def attachmentPairCheckCached (n q : Nat) (targets : List Rows) (middle : Rows)
    (middleLower : Vector Nat (n+1))
    (p : Fin n) (second : Fin (n+1) × DownUpDescriptor) : Bool :=
  let w := second.1
  let full := appendDownUp (n+1) middle second.2
  let up := upperMasks (n+2) full
  let down := appendLowerCache (n+1) middleLower second.2
  let mark := markFloorCheckOnMasks (n+1) q targets full up down
  mark p.castSucc.castSucc &&
    (if w.val < n ∧ w.val ≠ p.val then mark w.castSucc else true)

private theorem attachmentPairCheckCached_eq (n q : Nat) (targets : List Rows) (middle : Rows)
    (p : Fin n) (second : Fin (n+1) × DownUpDescriptor) :
    attachmentPairCheckCached n q targets middle (lowerMasks (n+1) middle) p second =
      attachmentPairCheck n q targets middle p second := by
  simp only [attachmentPairCheckCached, attachmentPairCheck, appendLowerCache_eq]

def twoBeatRowsCheckCached (n q : Nat) (targets : List Rows) (r : Rows) : Bool :=
  (cachedBeatAttachments n r).all fun first =>
    let middle := appendDownUp n r first.2
    let lower := lowerMasks (n+1) middle
    (cachedBeatAttachments (n+1) middle).all (attachmentPairCheckCached n q targets middle lower first.1)

theorem twoBeatRowsCheckCached_eq (n q : Nat) (targets : List Rows) (r : Rows) :
    twoBeatRowsCheckCached n q targets r = twoBeatRowsCheck n q targets r := by
  have equal (middle : Rows) (p : Fin n) :
      attachmentPairCheckCached n q targets middle (lowerMasks (n+1) middle) p =
        attachmentPairCheck n q targets middle p :=
    funext (attachmentPairCheckCached_eq n q targets middle p)
  simp only [twoBeatRowsCheckCached, twoBeatRowsCheck, equal]

#print axioms twoBeatRowsCheckCached_eq
end FiniteTopology.WeakDeletionAddSixTwoBeat
