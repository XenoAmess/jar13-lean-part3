module

public import FiniteTopologyR865OriginalOneBeat732ForcedAnchor
public import FiniteTopologyR865OriginalOneBeat723AttachedCheck
public import FiniteTopologyR865OriginalOneBeat732TargetFloorBank
public import FiniteTopologyR865OriginalTwoBeatMarkFloor
import all FiniteTopologyModernSharpDropProof
import all FiniteTopologyR865OriginalCoreExtremeStructures
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat R490FloorChecks WeakTwoBlockDrop WeakDeletionAddSixTwoBeat
open private beatDeletion_ordinary_connected not_isolated_of_connected from FiniteTopologyModernSharpDropProof
open private mapUpBeat mapDownBeat from FiniteTopologyR865OriginalCoreExtremeStructures

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def checked732AttachedMark (r : Rows) (entry : Fin 12 × DownUpDescriptor) : Bool :=
  markFloorCheck 12 3 original732TargetKeys (appendDownUp 12 r entry.2) entry.1.castSucc

def check732Core (r : Rows) : Bool :=
  sourceGateForAttachedCheck 12 3 7 7 r ||
    (cachedBeatAttachments 12 r).all (checked732AttachedMark r)

theorem original_732_no_two_cover_of_checked_attached_rows
    {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
    (checked : (layouts 3 2 7).all check732Core = true)
    (x : P) (point : IsWeakPoint x) (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    {v : P} (beat : UpBeat v ∨ DownBeat v) (core : NoBeat {y : P // y ≠ v})
    (many : 1 < Nat.card {y : P // y ≠ v})
    (shape : letI : Fintype {y : P // y ≠ v} := Fintype.ofFinite _
      (minima {y : P // y ≠ v}).card = 3 ∧ (middle {y : P // y ≠ v}).card = 2 ∧
        (maxima {y : P // y ≠ v}).card = 7)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2) :
    False := by
  classical
  let Q := {y : P // y ≠ v}
  letI : Fintype Q := Fintype.ofFinite _
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp many
  obtain ⟨ordinary, base, reaches⟩ := beatDeletion_ordinary_connected x connected beat before
  obtain ⟨mins,mids,maxs⟩ := shape
  change (minima Q).card = 3 at mins
  change (middle Q).card = 2 at mids
  change (maxima Q).card = 7 at maxs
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
  have options : (cachedBeatAttachments 12 r).all (checked732AttachedMark r) = true := by
    simpa only [check732Core,sourceGateForAttachedCheck_eq,gate,Bool.false_or] using valid
  have distinct : x ≠ v := fun eq => notBeat (eq.symm ▸ beat)
  obtain ⟨w, attached⟩ : ∃ w, BeatDominatedBy v w := by
    rcases beat with ⟨z, vz, least⟩ | ⟨z, zv, greatest⟩
    · exact ⟨z,Or.inl ⟨vz,least⟩⟩
    · exact ⟨z,Or.inr ⟨zv,greatest⟩⟩
  have isMark : w = x := mark_eq_dominator_of_one_beat_core_with_two_middles
    attached distinct ⟨mids.le,maxs.le.trans (by decide)⟩ point before after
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
  have bank : TargetFloorBank 3 original732TargetKeys := by
    intro n b rows order size member cover
    exact (by decide : 3 ≤ 4).trans (original732TargetFloorBank order size member cover)
  have floor := ordinary_floor_of_markFloorCheck encode.order mark accepted bank localPoint localNonBeat
    (after.of_homeomorph (lowerSetHomeomorph delete))
  omega

#print axioms original_732_no_two_cover_of_checked_attached_rows

end FiniteTopology.WeakTwoThirteenSevenTwoModern
