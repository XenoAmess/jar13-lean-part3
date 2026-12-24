module

public import FiniteTopologyR490FloorMarkedCover
public import FiniteTopologyR490ArchivedFastBranchCheck
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

/-! Check an individual named candidate mark in the two-beat replay. -/

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology WeakDeletionMaskedBeat WeakTwoBlockDrop
open R490FloorChecks

def markFloorCheckOnMasks (n q : Nat) (targets : List Rows) (r : Rows)
    (up down : Vector Nat (n+1)) (x : Fin (n+1)) : Bool :=
  if maskedBeat up down (fullMask (n+1)) x || !maskedWeak up down x then true
  else
    branchFloorCheckFast n q (vertexDeletionRows r x) ||
      let packed := compressedRows r (fastCoreAfterDeletion up down x)
      branchFloorCheckFast packed.length q packed || targets.contains packed

def markFloorCheck (n q : Nat) (targets : List Rows) (r : Rows) (x : Fin (n+1)) : Bool :=
  markFloorCheckOnMasks n q targets r (upperMasks (n+1) r) (lowerMasks (n+1) r) x

theorem ordinary_floor_of_markFloorCheck
    {n q : Nat} {r : Rows} {targets : List Rows} (ord : StrictOrder (n+1) r)
    (x : CategoryOrder ord) (checked : markFloorCheck n q targets r x = true)
    (bank : TargetFloorBank q targets)
    (point : IsWeakPoint x) (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet {y : CategoryOrder ord // y ≠ x}) b) :
    q ≤ b := by
  let label : Fin (n+1) := x
  change markFloorCheck n q targets r label = true at checked
  have yes : maskedWeak (upperMasks (n+1) r) (lowerMasks (n+1) r) label = true :=
    (maskedWeak_iff ord label).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) x.val).mpr
        ((weakWithin_iff_isWeakPoint ord x).mpr point))
  have no : maskedBeat (upperMasks (n+1) r) (lowerMasks (n+1) r) (fullMask (n+1)) label = false := by
    rw [maskedBeat_eq, activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun beat => notBeat ((beatWithin_full_iff ord x).mp beat))
  have outcomes : branchFloorCheck n q (vertexDeletionRows r label) = true ∨
      branchFloorCheck (compressedRows r (rowCoreAfterDeletion (n+1) r x.val)).length q
        (compressedRows r (rowCoreAfterDeletion (n+1) r x.val)) = true ∨
      compressedRows r (rowCoreAfterDeletion (n+1) r x.val) ∈ targets := by
    simpa only [markFloorCheck, markFloorCheckOnMasks, yes, no,
      Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, fastCoreAfterDeletion_eq,
      branchFloorCheckFast_eq, Bool.or_eq_true, List.contains_iff_mem] using checked
  rcases outcomes with direct | reduced | known
  · let target := vertexDeletionRows_strictOrder ord label
    let iso : CategoryOrder target ≃o {y : CategoryOrder ord // y ≠ x} :=
      deleteMarkOrderIso ord target label (by
      intro i j
      simp only [labelLE, vertexDeletionRows_strict, Fin.succAbove_right_injective.eq_iff])
    exact branchFloorCheck_sound target direct (cover.of_homeomorph (lowerSetHomeomorph iso))
  · let live := rowCoreAfterDeletion (n+1) r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    change branchFloorCheck (compressedRows r live).length q (compressedRows r live) = true at reduced
    rw [show (compressedRows r live).length = live.length by simp [compressedRows]] at reduced
    exact branchFloorCheck_sound model reduced (cover_of_compressed_survivor ord x cover)
  · let live := rowCoreAfterDeletion (n+1) r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact bank model (by simp [compressedRows]) known (cover_of_compressed_survivor ord x cover)

#print axioms ordinary_floor_of_markFloorCheck

end FiniteTopology.WeakDeletionAddSixTwoBeat
