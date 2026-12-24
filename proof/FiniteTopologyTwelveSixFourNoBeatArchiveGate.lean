module

public import FiniteTopologyTwelveSixFourCoveredPrefix
public import FiniteTopologyTwelveDeepSixFourSmallBanks
public import FiniteTopologyTwelveSixFourFloorSurvivor
public import FiniteTopologyGreedyWeakCheck

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat
open R490FloorChecks Prefix TwelveOrdinarySixFourResidualCoverage

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

structure SourceAddress where
  row : Rows
  group : Nat
  index : Nat

def SourceAddress.bank (pending : List Rows) (address : SourceAddress) : List Rows :=
  match address.group with
  | 0 => TwelveOrdinarySixResidualSourceExclusions.rows
  | 1 => noBeatSourceKeys
  | _ => pending

def SourceAddress.check (pending : List Rows) (address : SourceAddress) : Bool :=
  (address.bank pending)[address.index]? == some address.row

def bucketIndex (r : Rows) : Nat :=
  ((r[0]?.getD 0) + 31 * (r[1]?.getD 0) + 131 * (r[2]?.getD 0) +
    271 * (r[3]?.getD 0)) % 127

def sourceLookup (buckets : Array (List SourceAddress)) (row : Rows) : Bool :=
  ((buckets[bucketIndex row]?).getD []).any (fun entry => entry.row == row)

theorem source_of_address {pending : List Rows} {buckets : Array (List SourceAddress)}
    (certified : buckets.toList.flatten.all (SourceAddress.check pending) = true)
    {row : Rows} (found : sourceLookup buckets row = true) :
    row ∈ TwelveOrdinarySixResidualSourceExclusions.rows ∨
      row ∈ noBeatSourceKeys ∨ row ∈ pending := by
  unfold sourceLookup at found
  cases selected : buckets[bucketIndex row]? with
  | none => simp [selected] at found
  | some entries =>
    have hit : entries ∈ buckets.toList := Array.mem_def.mp (Array.mem_of_getElem? selected)
    obtain ⟨address, member, raw⟩ :=
      List.any_eq_true.mp (show entries.any (fun entry => entry.row == row) = true by
        simpa only [selected, Option.getD_some] using found)
    have archived := List.mem_flatten.mpr ⟨entries, hit, member⟩
    have accepted := List.all_eq_true.mp certified address archived
    have listed : address.row ∈ address.bank pending :=
      List.mem_of_getElem? (beq_iff_eq.mp accepted)
    have rawEq := beq_iff_eq.mp raw
    subst row
    cases group : address.group with
    | zero =>
      exact Or.inl (by simpa only [SourceAddress.bank, group] using listed)
    | succ rest =>
      cases rest with
      | zero => exact Or.inr (Or.inl (by simpa only [SourceAddress.bank, group] using listed))
      | succ rest => exact Or.inr (Or.inr (by simpa only [SourceAddress.bank, group] using listed))

def noWeakMark (row : Rows) : Bool :=
  let up := upperMasks 12 row
  let down := lowerMasks 12 row
  (List.finRange 12).all (fun mark => !maskedWeak up down mark)

def archivedRowCheck (m k : Nat) (buckets : Array (List SourceAddress)) (row : Rows) : Bool :=
  (coreRejected 12 m k 6 row || sourceLookup buckets row) || noWeakMark row

def pendingCheck (targets : List Rows) (row : Rows) : Bool :=
  let up := upperMasks 12 row
  let down := lowerMasks 12 row
  (List.finRange 12).all (fun mark =>
    !maskedWeak up down mark || targets.contains (Floor.survivor row mark))

theorem maskedWeak_of_weak {n : Nat} {r : Rows} (order : StrictOrder n r)
    (mark : CategoryOrder order) (weak : IsWeakPoint mark) :
    maskedWeak (upperMasks n r) (lowerMasks n r) (show Fin n from mark) = true :=
  (maskedWeak_iff order mark).mpr
    ((greedyWeakCheck_iff order List.nodup_range (fun _ => List.mem_range.mp) mark.val).mpr
      ((weakWithin_iff_isWeakPoint order mark).mpr weak))

theorem excludes_archived_noBeat {M : MarkedOrder.{0}} [Fintype M.Point] [DecidableEq M.Point]
    {m t k j : Nat} (width : m+t+k = 12) (size : Nat.card M.Point = 12)
    (actual : HasAtlasProfile M 6 2 4 j) (core : NoBeat M.Point)
    (mins : (minima M.Point).card = m) (mids : (middle M.Point).card = t)
    (peaks : (maxima M.Point).card = k)
    {buckets : Array (List SourceAddress)} {pending targets : List Rows}
    (checked : (prefixes m t).all (coveredPrefixAll 12 k (archivedRowCheck m k buckets)) = true)
    (archive : buckets.toList.flatten.all (SourceAddress.check pending) = true)
    (routes : pending.all (pendingCheck targets) = true) (lower : Floor.Denied targets) :
    False := by
  classical
  obtain ⟨_, _, connected, ends⟩ := actual
  obtain ⟨weakPoint, before, after⟩ := ends.holds
  have paths := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨row, tested, sorted, length, order, ⟨labels⟩⟩ :=
    exists_tested_noBeat_prefix_row width (by omega) paths core mins mids peaks checked
  let mark := labels.symm M.mark
  have pin : labels mark = M.mark := labels.apply_symm_apply M.mark
  have old := before.of_orderIso labels
  have modelClean := (noBeat_orderIso_iff labels).mpr core
  have reaches (z : CategoryOrder order) : (comparabilitySetoid (CategoryOrder order)).r z mark := by
    have preserve (a b : M.Point) :
        (a ≤ b ∨ b ≤ a) → labels.symm a ≤ labels.symm b ∨ labels.symm b ≤ labels.symm a :=
      fun edge => edge.imp (fun h => labels.symm.monotone h) (fun h => labels.symm.monotone h)
    have walk : (comparabilitySetoid (CategoryOrder order)).r (labels.symm (labels z)) mark :=
      Relation.ReflTransGen.lift labels.symm preserve (labels z) M.mark (paths (labels z))
    simpa only [labels.symm_apply_apply] using walk
  have translated : (maxima (CategoryOrder order)).card = k :=
    (maxCount_eq order).symm.trans (count_of_iso order labels peaks)
  have sourceRejected :=
    sourceFails_false_noBeat order length sorted mark reaches modelClean translated old
  have localWeak := (isWeakPoint_orderIso_iff labels mark).mpr (pin.symm ▸ weakPoint)
  have markPass := maskedWeak_of_weak order mark localWeak
  simp only [archivedRowCheck, Bool.or_eq_true] at tested
  rcases tested with (rejected | listed) | noWeak
  · simp [sourceFails, rejected] at sourceRejected
  · rcases source_of_address archive listed with excluded | small | candidate
    · exact TwelveOrdinarySixResidualSourceExclusions.excludes_deep_six order length
        (by decide) excluded old
    · exact old.1.2 5 (by decide) (noBeatSourceBank order length small)
    · have onMark : !maskedWeak (upperMasks 12 row) (lowerMasks 12 row) mark ||
          targets.contains (Floor.survivor row (show Fin 12 from mark)) := by
        have passes := List.all_eq_true.mp routes row candidate
        have onMark := List.all_eq_true.mp passes mark (List.mem_finRange mark)
        simpa only [pendingCheck] using onMark
      have found : Floor.survivor row (show Fin 12 from mark) ∈ targets := by
        apply List.contains_iff_mem.mp
        simpa only [markPass, Bool.not_true, Bool.false_or] using onMark
      let targetIso : {y : CategoryOrder order // y ≠ mark} ≃o {y : M.Point // y ≠ M.mark} :=
        ⟨labels.toEquiv.subtypeEquiv (fun y => not_congr (by
          change (y = mark) ↔ (labels y = M.mark)
          rw [← pin, labels.injective.eq_iff])), labels.map_rel_iff'⟩
      exact Floor.excluded_after_deletion lower order mark found (after.of_orderIso targetIso)
  · have misses := List.all_eq_true.mp noWeak mark (List.mem_finRange mark)
    simp only [noWeakMark, markPass, Bool.not_true, Bool.false_eq_true] at misses

#print axioms source_of_address
#print axioms maskedWeak_of_weak
#print axioms excludes_archived_noBeat

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
