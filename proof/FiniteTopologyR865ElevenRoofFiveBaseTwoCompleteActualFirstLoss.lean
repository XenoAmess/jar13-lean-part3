module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoComplete
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges000To014Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges014To028Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges028To042Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges042To056Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges056To070Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges070To084Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges084To098Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges098To112Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges112To126Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges126To140Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges140To154Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges154To168Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges168To182Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges182To196Dispositions
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteRanges196To202Dispositions

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem all_original_model_dispositions : OriginalTwoRelationDispositionBank
    (ranges.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((Ranges000To014.flatMap RoutedRange.models) ++ ((Ranges014To028.flatMap RoutedRange.models) ++ ((Ranges028To042.flatMap RoutedRange.models) ++ ((Ranges042To056.flatMap RoutedRange.models) ++ ((Ranges056To070.flatMap RoutedRange.models) ++ ((Ranges070To084.flatMap RoutedRange.models) ++ ((Ranges084To098.flatMap RoutedRange.models) ++ ((Ranges098To112.flatMap RoutedRange.models) ++ ((Ranges112To126.flatMap RoutedRange.models) ++ ((Ranges126To140.flatMap RoutedRange.models) ++ ((Ranges140To154.flatMap RoutedRange.models) ++ ((Ranges154To168.flatMap RoutedRange.models) ++ ((Ranges168To182.flatMap RoutedRange.models) ++ ((Ranges182To196.flatMap RoutedRange.models) ++ ((Ranges196To202.flatMap RoutedRange.models) ++ []))))))))))))))) := by
    simpa only [ranges, List.flatMap_append, List.flatMap_nil, List.append_assoc, List.append_nil] using listed
  exact (OriginalTwoRelationDispositionBank.append coveredRanges000To014 (OriginalTwoRelationDispositionBank.append coveredRanges014To028 (OriginalTwoRelationDispositionBank.append coveredRanges028To042 (OriginalTwoRelationDispositionBank.append coveredRanges042To056 (OriginalTwoRelationDispositionBank.append coveredRanges056To070 (OriginalTwoRelationDispositionBank.append coveredRanges070To084 (OriginalTwoRelationDispositionBank.append coveredRanges084To098 (OriginalTwoRelationDispositionBank.append coveredRanges098To112 (OriginalTwoRelationDispositionBank.append coveredRanges112To126 (OriginalTwoRelationDispositionBank.append coveredRanges126To140 (OriginalTwoRelationDispositionBank.append coveredRanges140To154 (OriginalTwoRelationDispositionBank.append coveredRanges154To168 (OriginalTwoRelationDispositionBank.append coveredRanges168To182 (OriginalTwoRelationDispositionBank.append coveredRanges182To196 (OriginalTwoRelationDispositionBank.append coveredRanges196To202 (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim)))))))))))))))) member

theorem excludes_first_loss_at_actual_two_relation_base
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {lower : Fin 5 → Nat} (valid : BeatFreeMaximalAttachment 6 5 base lower)
    (order : StrictOrder 11 (maximalAttachmentRows 6 5 base lower))
    (labels : CategoryOrder order ≃o t) (clean : NoBeat t) (tall : ¬ HeightLEOne t) :
    False := by
  obtain ⟨_, _, located, matched⟩ := covers_attachment valid order labels clean tall
  exact excludes_at_actual_two_relation_model small weak rigid first missing path
    (all_original_model_dispositions located) matched

#print axioms all_original_model_dispositions
#print axioms excludes_first_loss_at_actual_two_relation_base

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
