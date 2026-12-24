module

public import FiniteTopologyR865Original227IndexedSecondWindow
public import FiniteTopologyR865Original227SplitMarkFloor
public import FiniteTopologyR865OriginalNoBeat13SmallRawTargetFloor
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyR865OriginalTwoBeatRowsCached
import all FiniteTopologyR865OriginalTwoBeatRowsIndexedPrefiltered

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology WeakDeletionMaskedBeat R490FloorChecks WeakDeletionAddSixTwoBeatRawFloor7
open private attachmentPairCheckCached_eq from FiniteTopologyR865OriginalTwoBeatRowsCached
open private attachmentPairCheckIndexedPrefiltered_eq from FiniteTopologyR865OriginalTwoBeatRowsIndexedPrefiltered

def Original227FirstCertificate (r : Rows) (p : Fin 11) (d : DownUpDescriptor) : Prop :=
  original227FirstCheckAt 3 r (p,d) = true ∨
    (markFloorCheck 11 3 WeakDeletionAddSixNoBeat.originalNoBeat13SmallTargetRows
      (appendDownUp 11 r d) p.castSucc = true ∧
      (original227IndexedSeconds r (p,d)).all (original227LastDominatorCheck (appendDownUp 11 r d)) = true)

theorem original227_floor_of_first_certificate
    {r : Rows} {d e : DownUpDescriptor} (p x : Fin 11) (w : Fin 12)
    (middle : StrictOrder 12 (appendDownUp 11 r d))
    (full : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 r d) e))
    (hit : x = p ∨ x.castSucc = w)
    (second : (w,e) ∈ original227IndexedSeconds r (p,d))
    (certificate : Original227FirstCertificate r p d)
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder full)) 7)
    (weak : IsWeakPoint (show CategoryOrder full from x.castSucc.castSucc))
    (notBeat : ¬ (UpBeat (show CategoryOrder full from x.castSucc.castSucc) ∨
      DownBeat (show CategoryOrder full from x.castSucc.castSucc)))
    {b : Nat}
    (cover : HasCategoricalOpenCover
      (WithLowerSet {z : CategoryOrder full // z ≠ x.castSucc.castSucc}) b) : 3 ≤ b := by
  rcases certificate with original | ⟨middleChecked,lastChecks⟩
  · rw [original227_first_check_eq_all_seconds] at original
    have pair := List.all_eq_true.mp original (w,e) second
    have raw : attachmentPairCheck 11 3 encodedTargetRows (appendDownUp 11 r d) p (w,e) = true := by
      simpa only [original227CheckSecondAt, Prod.fst, Prod.snd,
        attachmentPairCheckIndexedPrefiltered_eq middle p w e second,
        attachmentPairCheckCached_eq] using pair
    change (markFloorCheck 12 3 encodedTargetRows (appendDownUp 12 (appendDownUp 11 r d) e)
        p.castSucc.castSucc &&
      (if w.val < 11 ∧ w.val ≠ p.val then
        markFloorCheck 12 3 encodedTargetRows (appendDownUp 12 (appendDownUp 11 r d) e) w.castSucc
       else true)) = true at raw
    have named : markFloorCheck 12 3 encodedTargetRows (appendDownUp 12 (appendDownUp 11 r d) e)
        x.castSucc.castSucc = true := by
      by_cases same : x = p
      · subst x
        exact (Bool.and_eq_true_iff.mp raw).1
      · have mark := hit.resolve_left same
        subst w
        have different : x.val ≠ p.val := fun eq => same (Fin.ext eq)
        simpa only [ite_eq_left (show (x.castSucc : Fin 12).val < 11 ∧
          (x.castSucc : Fin 12).val ≠ p.val from ⟨x.isLt,different⟩)] using
          (Bool.and_eq_true_iff.mp raw).2
    have bank : TargetFloorBank 3 encodedTargetRows := by
      intro n count rows ord length member covers
      exact (by decide : 3 ≤ 4).trans (encodedTargetFloor ord length member covers)
    exact ordinary_floor_of_markFloorCheck full (show CategoryOrder full from x.castSucc.castSucc)
      named bank weak notBeat cover
  · obtain ⟨_, attached⟩ := cachedBeatAttachments_sound middle second
    have lastChecked := List.all_eq_true.mp lastChecks (w,e) second
    have bank : TargetFloorBank 3 WeakDeletionAddSixNoBeat.originalNoBeat13SmallTargetRows := by
      intro n count rows ord length member covers
      exact (by decide : 3 ≤ 4).trans
        (WeakDeletionAddSixNoBeat.original_noBeat13SmallTargetFloor ord length member covers)
    exact original227_floor_of_split_marks middle full p x w hit attached middleChecked
      lastChecked bank before weak notBeat cover

#print axioms original227_floor_of_first_certificate

end FiniteTopology.WeakDeletionAddSixTwoBeat
