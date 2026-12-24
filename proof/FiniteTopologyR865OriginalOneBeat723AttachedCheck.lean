module

public import FiniteTopologyR865OriginalSmallOneBeatBridge
public import FiniteTopologyR865OriginalCachedBeatAttachments
public import FiniteTopologyR490ArchivedNoBeatFast
public import FiniteTopologyLSCommutingBeatDeletion
public import ThirteenNoBeatShapeSupport
import all FiniteTopologyModernSharpDropProof
import all FiniteTopologyR865OriginalCoreExtremeStructures
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat R490FloorChecks WeakTwoBlockDrop
open private beatDeletion_ordinary_connected not_isolated_of_connected from FiniteTopologyModernSharpDropProof
open private mapUpBeat mapDownBeat from FiniteTopologyR865OriginalCoreExtremeStructures
open ThirteenNoBeatLayout (noWeakPoint_of_noBeat_two_minima_middle_le_three)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

/-- The original direct lower-cover check, restricted to the actual beat dominator. -/
def checkedAttachedMark (n : Nat) (r : Rows) (entry : Fin n × DownUpDescriptor) : Bool :=
  let full := appendDownUp n r entry.2
  let mark := entry.1.castSucc
  let upper := upperMasks (n+1) full
  let lower := lowerMasks (n+1) full
  maskedBeat upper lower (fullMask (n+1)) mark || !maskedWeak upper lower mark ||
    branchFloorCheckFast n 3 (vertexDeletionRows full mark)

def sourceGateForAttachedCheck (n m k a : Nat) (r : Rows) : Bool :=
  (!minimaDegreeSorted n m r || maxCount n r != k) ||
    (((List.finRange n).any (maskedBeat (upperMasks n r) (lowerMasks n r) (fullMask n))) ||
      disconnectedRow n r) ||
    (decide (k = a) && pairCheckFast n r)

theorem sourceGateForAttachedCheck_eq (n m k a : Nat) (r : Rows) :
    sourceGateForAttachedCheck n m k a r = coreRejected n m k a r := by
  simp only [sourceGateForAttachedCheck, coreRejected, pairCheckFast_eq]

def check723Core (r : Rows) : Bool :=
  sourceGateForAttachedCheck 12 2 7 7 r ||
    (cachedBeatAttachments 12 r).all (checkedAttachedMark 12 r)

theorem floor_of_checkedAttachedMark {n b : Nat} {r : Rows} {d : DownUpDescriptor}
    (ord : StrictOrder (n+1) (appendDownUp n r d)) (m : Fin n)
    (checked : checkedAttachedMark n r (m,d) = true)
    (point : IsWeakPoint (show CategoryOrder ord from m.castSucc))
    (notBeat : ¬ (UpBeat (show CategoryOrder ord from m.castSucc) ∨
      DownBeat (show CategoryOrder ord from m.castSucc)))
    (cover : HasCategoricalOpenCover (WithLowerSet {y : CategoryOrder ord // y ≠ m.castSucc}) b) :
    3 ≤ b := by
  let rows := appendDownUp n r d
  let label := m.castSucc
  have yes : maskedWeak (upperMasks (n+1) rows) (lowerMasks (n+1) rows) label = true :=
    (maskedWeak_iff ord label).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) label.val).mpr
        ((weakWithin_iff_isWeakPoint ord label).mpr point))
  have no : maskedBeat (upperMasks (n+1) rows) (lowerMasks (n+1) rows) (fullMask (n+1)) label = false := by
    rw [maskedBeat_eq,activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun beat => notBeat ((beatWithin_full_iff ord label).mp beat))
  change (maskedBeat (upperMasks (n+1) rows) (lowerMasks (n+1) rows) (fullMask (n+1)) label ||
    !maskedWeak (upperMasks (n+1) rows) (lowerMasks (n+1) rows) label ||
    branchFloorCheckFast n 3 (vertexDeletionRows rows label)) = true at checked
  have direct : branchFloorCheck n 3 (vertexDeletionRows rows label) = true := by
    simpa only [no,yes,Bool.false_or,Bool.not_true,branchFloorCheckFast_eq] using checked
  let target := vertexDeletionRows_strictOrder ord label
  let iso : CategoryOrder target ≃o {y : CategoryOrder ord // y ≠ label} :=
    deleteMarkOrderIso ord target label (by
      intro i j
      simp only [labelLE, vertexDeletionRows_strict, Fin.succAbove_right_injective.eq_iff])
  exact branchFloorCheck_sound target direct (cover.of_homeomorph (lowerSetHomeomorph iso))

theorem original_723_floor_of_checked_attached_rows
    {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P] {b : Nat}
    (checked : (layouts 2 3 7).all check723Core = true)
    (x : P) (point : IsWeakPoint x) (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    {v : P} (beat : UpBeat v ∨ DownBeat v) (core : NoBeat {y : P // y ≠ v})
    (many : 1 < Nat.card {y : P // y ≠ v})
    (shape : letI : Fintype {y : P // y ≠ v} := Fintype.ofFinite _
      (minima {y : P // y ≠ v}).card = 2 ∧ (middle {y : P // y ≠ v}).card = 3 ∧
        (maxima {y : P // y ≠ v}).card = 7)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    3 ≤ b := by
  classical
  let Q := {y : P // y ≠ v}
  letI : Fintype Q := Fintype.ofFinite _
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp many
  obtain ⟨ordinary, base, reaches⟩ := beatDeletion_ordinary_connected x connected beat before
  obtain ⟨mins,mids,maxs⟩ := shape
  change (minima Q).card = 2 at mins
  change (middle Q).card = 3 at mids
  change (maxima Q).card = 7 at maxs
  have noWeak := noWeakPoint_of_noBeat_two_minima_middle_le_three core mins mids.le
  have noIsolated := not_isolated_of_connected base reaches
  obtain ⟨r, found, sorted, coreOrder,⟨e⟩⟩ := covers_of_levels_sorted_minima core noIsolated mins mids maxs
  have valid := List.all_eq_true.mp checked r found
  have conn (i : CategoryOrder coreOrder) :
      (comparabilitySetoid (CategoryOrder coreOrder)).r i (e.symm base) := by
    have brought : (comparabilitySetoid (CategoryOrder coreOrder)).r
        (e.symm (e i)) (e.symm base) := (reaches (e i)).lift e.symm
      (fun _ _ h => h.imp (fun le => e.symm.monotone le) (fun le => e.symm.monotone le))
    simpa only [OrderIso.symm_apply_apply] using brought
  have old := ordinary.of_homeomorph (lowerSetHomeomorph e)
  have coreFree := (noBeat_orderIso_iff e).mpr core
  have gate := coreValid coreOrder (a := 7) (by decide) sorted (count_of_iso coreOrder e maxs) coreFree _ conn old
  have options : (cachedBeatAttachments 12 r).all (checkedAttachedMark 12 r) = true := by
    simpa only [check723Core,sourceGateForAttachedCheck_eq,gate,Bool.false_or] using valid
  have distinct : x ≠ v := fun eq => notBeat (eq.symm ▸ beat)
  obtain ⟨w, attached⟩ : ∃ w, BeatDominatedBy v w := by
    rcases beat with ⟨z, vz, least⟩ | ⟨z, zv, greatest⟩
    · exact ⟨z,Or.inl ⟨vz,least⟩⟩
    · exact ⟨z,Or.inr ⟨zv,greatest⟩⟩
  have isMark : w = x := by
    by_contra apart
    exact noWeak ⟨x,distinct⟩ (attached.commute_weakDeletion apart distinct point).1
  let encode := encodePinnedDownUp coreOrder v e
  let index : CategoryOrder coreOrder := e.symm ⟨x,distinct⟩
  have indexVal : (e index).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,distinct⟩)
  have named : encode.descriptor.IsBeatInsertionWith r index := by
    apply (encode.beatWitness_iff index).mp
    rw [indexVal, ← isMark]
    exact attached
  have accepted := List.all_eq_true.mp options (index,encode.descriptor)
    (mem_cachedBeatAttachments_of_admissible encode.admissible named)
  let mark : CategoryOrder encode.order := (show Fin 12 from index).castSucc
  have aligned : encode.iso mark = x := (encode.old index).trans indexVal
  have localPoint := (isWeakPoint_orderIso_iff encode.iso mark).mpr (aligned.symm ▸ point)
  have localNonBeat : ¬ (UpBeat mark ∨ DownBeat mark) := by
    intro h
    have preserved : UpBeat (encode.iso mark) ∨ DownBeat (encode.iso mark) :=
      h.elim (Or.inl ∘ mapUpBeat encode.iso) (Or.inr ∘ mapDownBeat encode.iso)
    exact notBeat (aligned ▸ preserved)
  let delete : {y : CategoryOrder encode.order // y ≠ mark} ≃o {y : P // y ≠ x} :=
    ⟨encode.iso.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = mark) ↔ (encode.iso y = x)
      rw [← aligned, encode.iso.injective.eq_iff])), encode.iso.map_rel_iff'⟩
  exact floor_of_checkedAttachedMark encode.order index accepted localPoint localNonBeat
    (after.of_homeomorph (lowerSetHomeomorph delete))

#print axioms sourceGateForAttachedCheck_eq
#print axioms floor_of_checkedAttachedMark
#print axioms original_723_floor_of_checked_attached_rows

end FiniteTopology.WeakTwoThirteenSevenTwoModern
