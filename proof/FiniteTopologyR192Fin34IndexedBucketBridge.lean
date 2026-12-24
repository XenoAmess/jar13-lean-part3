module

public import FiniteTopologyR192Fin34RetainedBuckets
public import FiniteTopologyR192ThreeMinimaTwoMiddleFourReplay
import all FiniteTopologyR192RetainedAlignmentData

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R192Fin34Buckets R192RetainedAlignment R192RestoredOldCovers
open WeakDeletionMaskedBeat WeakTwoBlockDrop R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 30000

theorem fin34SourceKeys_eq : sourceKeys.toList = oldCoverRows.map (·.source.toList) := rfl

theorem fin34SurvivorKeys_eq :
    survivorKeys.toList = threeColorRows.map (fun entry => (entry.width, entry.source.toList)) := rfl

def bucketOldCover (rows : Rows) : Bool :=
  indexedBucketLookup sourceHash sourceKeys sourceBuckets rows

def bucketThreeColour {n : Nat} (rows : Rows) (mark : Fin n) : Bool :=
  let live := fastCoreAfterDeletion (upperMasks n rows) (lowerMasks n rows) mark
  indexedBucketLookup survivorHash survivorKeys survivorBuckets (live.length, compressedRows rows live)

theorem bucketOldCover_eq (rows : Rows) : bucketOldCover rows = originalOldCoverHolds rows := by
  unfold bucketOldCover
  rw [indexedBucketLookup_eq_contains sourceHash sourceKeys sourceBuckets sourceBuckets_cover, fin34SourceKeys_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map, originalOldCoverHolds, List.any_eq_true, beq_iff_eq]

theorem bucketThreeColour_eq {n : Nat} (rows : Rows) (mark : Fin n) :
    bucketThreeColour rows mark = originalThreeColourHolds rows mark := by
  unfold bucketThreeColour originalThreeColourHolds
  rw [indexedBucketLookup_eq_contains survivorHash survivorKeys survivorBuckets survivorBuckets_cover,
      fin34SurvivorKeys_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]

def markAcceptedIndexed (seed : Rows) (mark : Fin 12) (desc : DownUpDescriptor) : Bool :=
  let row := appendDownUp 12 seed desc
  let up := upperMasks 13 row
  let down := lowerMasks 13 row
  !maskedWeak up down mark.castSucc ||
    maskedBeat up down (fullMask 13) mark.castSucc ||
    ExposedRowFour.survivorCheck 13 row mark.castSucc ||
    bucketThreeColour row mark.castSucc

def coveredIndexed (seed : Rows) : Bool :=
  coreRejected 12 3 7 6 seed || bucketOldCover seed ||
    (List.finRange 12).all fun mark =>
      !meetsPeakThreshold 3 seed mark ||
        (beatInsertionDescriptorsAtDominator seed mark).all (markAcceptedIndexed seed mark)

theorem coveredIndexed_eq (seed : Rows) : coveredIndexed seed = covered seed := by
  have fixed (mark : Fin 12) : markAcceptedIndexed seed mark = markAccepted seed mark := by
    funext desc
    simp only [markAcceptedIndexed, markAccepted, bucketThreeColour_eq]
  simp only [coveredIndexed, covered, bucketOldCover_eq, fixed]

#print axioms fin34SourceKeys_eq
#print axioms fin34SurvivorKeys_eq
#print axioms coveredIndexed_eq

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
