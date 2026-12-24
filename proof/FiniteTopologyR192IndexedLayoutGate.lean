module

public import FiniteTopologyR192Fin34IndexedBucketBridge
import all FiniteTopologyLSWeakDeletionLevelLayouts
import all FiniteTopologyR192ThreeMinimaTwoMiddleFourReplay

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open R490FloorChecks OneBeatOldPeaks

def indexedCoreGate (seed : Rows) : Bool :=
  coreRejected 12 3 7 6 seed || bucketOldCover seed

def indexedFinalGate (seed : Rows) : Bool :=
  (List.finRange 12).all fun mark =>
    !meetsPeakThreshold 3 seed mark ||
      (beatInsertionDescriptorsAtDominator seed mark).all (markAcceptedIndexed seed mark)

theorem indexedLayoutChecks_of_final_gate (window : List Rows)
    (attachments : (window.filter fun row => !indexedCoreGate row).all indexedFinalGate = true) :
    window.all coveredCached = true := by
  rw [show coveredCached = covered from funext coveredCached_eq,
      ← show coveredIndexed = covered from funext coveredIndexed_eq]
  apply List.all_eq_true.mpr
  intro row listed
  have exactCheck : coveredIndexed row = (indexedCoreGate row || indexedFinalGate row) := by
    simp only [coveredIndexed, indexedCoreGate, indexedFinalGate, Bool.or_assoc]
  rw [exactCheck]
  cases known : indexedCoreGate row with
  | true => simp
  | false =>
    have kept : row ∈ window.filter (fun row => !indexedCoreGate row) :=
      List.mem_filter.mpr ⟨listed, by simp [known]⟩
    simpa using List.all_eq_true.mp attachments row kept

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def original4552AttachmentRows : List Rows :=
  ((first.drop 4552).take 256).filter fun row => !indexedCoreGate row

#print axioms indexedLayoutChecks_of_final_gate

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
