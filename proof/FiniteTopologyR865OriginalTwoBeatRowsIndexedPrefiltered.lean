module

public import FiniteTopologyR865OriginalTwoBeatRowsCached
public import FiniteTopologyR865OriginalTwoBeatTarget7Index
public import FiniteTopologyR865OriginalPreservedAttachment

@[expose] public section

/-! Share the first attachment's weakness test across the second-step
    entries when the second attachment uses a different dominator. -/

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology WeakDeletionMaskedBeat WeakDeletionAddSixTwoBeatRawFloor7

def attachmentPairCheckIndexedPrefiltered (n q : Nat) (middle : Rows)
    (middleLower : Vector Nat (n+1)) (p : Fin n) (midWeak : Bool)
    (second : Fin (n+1) × DownUpDescriptor) : Bool :=
  let w := second.1
  let runFirst := midWeak || (p.castSucc == w)
  if runFirst || decide (w.val < n ∧ w.val ≠ p.val) then
    let full := appendDownUp (n+1) middle second.2
    let up := upperMasks (n+2) full
    let down := appendLowerCache (n+1) middleLower second.2
    let mark := markFloorOnOriginalTwoBeatIndex (n+1) q full up down
    (if runFirst then mark p.castSucc.castSucc else true) &&
      (if w.val < n ∧ w.val ≠ p.val then mark w.castSucc else true)
  else true

private theorem maskedWeak_full_iff {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (x : CategoryOrder ord) :
    maskedWeak (upperMasks n r) (lowerMasks n r) x = true ↔ IsWeakPoint x :=
  (maskedWeak_iff ord x).trans
    ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) x.val).trans
      (weakWithin_iff_isWeakPoint ord x))

private theorem attachmentPairCheckIndexedPrefiltered_eq
    {n q : Nat} {middle : Rows}
    (ord : StrictOrder (n+1) middle) (p : Fin n)
    (w : Fin (n+1)) (e : DownUpDescriptor)
    (member : (w,e) ∈ cachedBeatAttachments (n+1) middle) :
    attachmentPairCheckIndexedPrefiltered n q middle (lowerMasks (n+1) middle) p
      (maskedWeak (upperMasks (n+1) middle) (lowerMasks (n+1) middle) p.castSucc) (w,e) =
      attachmentPairCheckCached n q encodedTargetRows middle (lowerMasks (n+1) middle) p (w,e) := by
  let check := maskedWeak (upperMasks (n+1) middle) (lowerMasks (n+1) middle) p.castSucc
  let runFirst := check || (p.castSucc == w)
  let full := appendDownUp (n+1) middle e
  have harmless (rejected : runFirst = false) :
      markFloorOnOriginalTwoBeatIndex (n+1) q full (upperMasks (n+2) full)
        (appendLowerCache (n+1) (lowerMasks (n+1) middle) e) p.castSucc.castSucc = true := by
    have notWeak : check = false := Bool.eq_false_iff.mpr (fun hit => by
      simp [runFirst, hit] at rejected)
    have away : p.castSucc ≠ w := fun hit => by
      simp [runFirst, hit] at rejected
    have midNotWeak : ¬ IsWeakPoint (show CategoryOrder ord from p.castSucc) := fun weak => by
      have hit := (maskedWeak_full_iff ord (show CategoryOrder ord from p.castSucc)).mpr weak
      change check = true at hit
      simp [notWeak] at hit
    obtain ⟨admissible, dominates⟩ := cachedBeatAttachments_sound ord member
    have extended : StrictOrder (n+2) full := appendDownUp_strictOrder_of_admissible ord admissible
    have fullNotWeak : maskedWeak (upperMasks (n+2) full) (lowerMasks (n+2) full)
        p.castSucc.castSucc = false := Bool.eq_false_iff.mpr (fun hit => by
      have weak := (maskedWeak_full_iff extended
        (show CategoryOrder extended from p.castSucc.castSucc)).mp hit
      exact midNotWeak ((isWeakPoint_append_castSucc_iff_of_ne_attachment ord extended
        w dominates p.castSucc away).mp weak))
    simp only [appendLowerCache_eq, markFloorOnOriginalTwoBeatIndex_eq, markFloorCheckOnMasks, full, fullNotWeak,
      Bool.not_false, Bool.or_true, ite_true]
  cases gate : runFirst with
  | true =>
    have gate' : (maskedWeak (upperMasks (n+1) middle) (lowerMasks (n+1) middle) p.castSucc ||
        (p.castSucc == w)) = true := gate
    simp only [attachmentPairCheckIndexedPrefiltered, attachmentPairCheckCached, gate',
      Bool.true_or, ite_true, markFloorOnOriginalTwoBeatIndex_eq]
  | false =>
    have gate' : (maskedWeak (upperMasks (n+1) middle) (lowerMasks (n+1) middle) p.castSucc ||
        (p.castSucc == w)) = false := gate
    have known : markFloorOnOriginalTwoBeatIndex (n+1) q (appendDownUp (n+1) middle e)
        (upperMasks (n+2) (appendDownUp (n+1) middle e))
        (appendLowerCache (n+1) (lowerMasks (n+1) middle) e) p.castSucc.castSucc = true :=
      harmless gate
    rw [markFloorOnOriginalTwoBeatIndex_eq] at known
    by_cases second : w.val < n ∧ w.val ≠ p.val <;>
      simp [attachmentPairCheckIndexedPrefiltered, attachmentPairCheckCached, gate', second, known, markFloorOnOriginalTwoBeatIndex_eq]

private theorem listAll_congr_on_members {α : Type} {entries : List α} {f g : α → Bool}
    (equal : ∀ i ∈ entries, f i = g i) : entries.all f = entries.all g := by
  induction entries with
  | nil => rfl
  | cons entry entries next =>
    rw [List.all_cons, List.all_cons, equal entry List.mem_cons_self,
      next (fun i member => equal i (List.mem_cons_of_mem _ member))]

def twoBeatRowsCheckIndexedPrefilteredValid (n q : Nat) (r : Rows) : Bool :=
  (cachedBeatAttachments n r).all fun first =>
    let middle := appendDownUp n r first.2
    let lower := lowerMasks (n+1) middle
    let weak := maskedWeak (upperMasks (n+1) middle) lower first.1.castSucc
    (cachedBeatAttachments (n+1) middle).all
      (attachmentPairCheckIndexedPrefiltered n q middle lower first.1 weak)

private theorem twoBeatRowsCheckIndexedPrefilteredValid_eq (n q : Nat) (r : Rows)
    (ord : StrictOrder n r) : twoBeatRowsCheckIndexedPrefilteredValid n q r =
      twoBeatRowsCheckCached n q encodedTargetRows r := by
  unfold twoBeatRowsCheckIndexedPrefilteredValid twoBeatRowsCheckCached
  apply listAll_congr_on_members
  rintro ⟨p,d⟩ first
  obtain ⟨admissible,_⟩ := cachedBeatAttachments_sound ord first
  have middle := appendDownUp_strictOrder_of_admissible ord admissible
  apply listAll_congr_on_members
  rintro ⟨w,e⟩ second
  exact attachmentPairCheckIndexedPrefiltered_eq middle p w e second

def twoBeatRowsCheckIndexedPrefiltered (n q : Nat) (r : Rows) : Bool :=
  if orderCheck n r then twoBeatRowsCheckIndexedPrefilteredValid n q r
  else twoBeatRowsCheckCached n q encodedTargetRows r

theorem twoBeatRowsCheckIndexedPrefiltered_eq (n q : Nat) (r : Rows) :
    twoBeatRowsCheckIndexedPrefiltered n q r = twoBeatRowsCheck n q encodedTargetRows r := by
  rw [← twoBeatRowsCheckCached_eq]
  unfold twoBeatRowsCheckIndexedPrefiltered
  split
  · rename_i valid
    exact twoBeatRowsCheckIndexedPrefilteredValid_eq n q r (orderCheck_sound valid)
  · rfl

#print axioms twoBeatRowsCheckIndexedPrefiltered_eq
end FiniteTopology.WeakDeletionAddSixTwoBeat
