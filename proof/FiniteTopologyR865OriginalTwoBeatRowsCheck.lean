module

public import FiniteTopologyR865OriginalTwoBeatMarkFloor
public import FiniteTopologyR865OriginalCachedBeatAttachments

@[expose] public section

/-! Replay just the old labels of the two named beat attachments. -/

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology WeakDeletionMaskedBeat R490FloorChecks

def attachmentPairCheck (n q : Nat) (targets : List Rows) (middle : Rows)
    (p : Fin n) (second : Fin (n+1) × DownUpDescriptor) : Bool :=
  let w := second.1
  let full := appendDownUp (n+1) middle second.2
  let up := upperMasks (n+2) full
  let down := lowerMasks (n+2) full
  let mark := markFloorCheckOnMasks (n+1) q targets full up down
  mark p.castSucc.castSucc &&
    (if w.val < n ∧ w.val ≠ p.val then mark w.castSucc else true)

def twoBeatRowsCheck (n q : Nat) (targets : List Rows) (r : Rows) : Bool :=
  (cachedBeatAttachments n r).all fun first =>
    let middle := appendDownUp n r first.2
    (cachedBeatAttachments (n+1) middle).all (attachmentPairCheck n q targets middle first.1)

theorem markFloorCheck_of_twoBeatRowsCheck
    {n q : Nat} {targets : List Rows} {r : Rows} {d e : DownUpDescriptor}
    {p : Fin n} {w : Fin (n+1)} {x : Fin n}
    (checked : twoBeatRowsCheck n q targets r = true)
    (first : (p,d) ∈ cachedBeatAttachments n r)
    (second : (w,e) ∈ cachedBeatAttachments (n+1) (appendDownUp n r d))
    (hit : x = p ∨ x.castSucc = w) :
    markFloorCheck (n+1) q targets (appendDownUp (n+1) (appendDownUp n r d) e)
      x.castSucc.castSucc = true := by
  have outer := List.all_eq_true.mp checked (p,d) first
  have inner := List.all_eq_true.mp outer (w,e) second
  change (markFloorCheck (n+1) q targets (appendDownUp (n+1) (appendDownUp n r d) e)
      p.castSucc.castSucc &&
    (if w.val < n ∧ w.val ≠ p.val then
      markFloorCheck (n+1) q targets (appendDownUp (n+1) (appendDownUp n r d) e) w.castSucc
    else true)) = true at inner
  by_cases equal : x = p
  · subst x
    exact (Bool.and_eq_true_iff.mp inner).1
  · have right := hit.resolve_left equal
    subst w
    have distinct : x.val ≠ p.val := fun eq => equal (Fin.ext eq)
    simpa only [if_pos (show (x.castSucc : Fin (n+1)).val < n ∧
        (x.castSucc : Fin (n+1)).val ≠ p.val from ⟨x.isLt, distinct⟩)] using
      (Bool.and_eq_true_iff.mp inner).2

theorem ordinary_floor_of_twoBeatRowsCheck
    {n q : Nat} {targets : List Rows} {r : Rows} {d e : DownUpDescriptor}
    {p : Fin n} {w : Fin (n+1)} {x : Fin n}
    (ord : StrictOrder (n+2) (appendDownUp (n+1) (appendDownUp n r d) e))
    (checked : twoBeatRowsCheck n q targets r = true)
    (first : (p,d) ∈ cachedBeatAttachments n r)
    (second : (w,e) ∈ cachedBeatAttachments (n+1) (appendDownUp n r d))
    (hit : x = p ∨ x.castSucc = w)
    (bank : TargetFloorBank q targets)
    (point : IsWeakPoint (show CategoryOrder ord from x.castSucc.castSucc))
    (notBeat : ¬ (UpBeat (show CategoryOrder ord from x.castSucc.castSucc) ∨
      DownBeat (show CategoryOrder ord from x.castSucc.castSucc)))
    {b : Nat} (cover : HasCategoricalOpenCover
      (WithLowerSet {y : CategoryOrder ord // y ≠ x.castSucc.castSucc}) b) :
    q ≤ b :=
  ordinary_floor_of_markFloorCheck ord (show CategoryOrder ord from x.castSucc.castSucc)
    (markFloorCheck_of_twoBeatRowsCheck checked first second hit) bank point notBeat cover

#print axioms ordinary_floor_of_twoBeatRowsCheck

end FiniteTopology.WeakDeletionAddSixTwoBeat
