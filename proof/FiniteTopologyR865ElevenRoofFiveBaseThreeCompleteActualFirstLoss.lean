module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt000To012
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt012To024
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt024To036
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt036To048
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt048To060
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt060To072
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt072To084
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt084To096
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt096To108
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt108To120
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt120To132
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteRowsAt132To133

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem original_range_groups :
    ranges = RowsAt000To012 ++
      (RowsAt012To024 ++
      (RowsAt024To036 ++
      (RowsAt036To048 ++
      (RowsAt048To060 ++
      (RowsAt060To072 ++
      (RowsAt072To084 ++
      (RowsAt084To096 ++
      (RowsAt096To108 ++
      (RowsAt108To120 ++
      (RowsAt120To132 ++
      (RowsAt132To133 ++
      []))))))))))) := rfl

theorem all_original_model_dispositions : PairBaseFourComplete.DispositionBank
    (ranges.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (RowsAt000To012.flatMap RoutedRange.models) ++
      ((RowsAt012To024.flatMap RoutedRange.models) ++
      ((RowsAt024To036.flatMap RoutedRange.models) ++
      ((RowsAt036To048.flatMap RoutedRange.models) ++
      ((RowsAt048To060.flatMap RoutedRange.models) ++
      ((RowsAt060To072.flatMap RoutedRange.models) ++
      ((RowsAt072To084.flatMap RoutedRange.models) ++
      ((RowsAt084To096.flatMap RoutedRange.models) ++
      ((RowsAt096To108.flatMap RoutedRange.models) ++
      ((RowsAt108To120.flatMap RoutedRange.models) ++
      ((RowsAt120To132.flatMap RoutedRange.models) ++
      ((RowsAt132To133.flatMap RoutedRange.models) ++
      []))))))))))) := by
    simpa only [original_range_groups, List.flatMap_append, List.flatMap_nil] using listed
  exact (PairBaseFourComplete.DispositionBank.append coveredRowsAt000To012 (PairBaseFourComplete.DispositionBank.append coveredRowsAt012To024 (PairBaseFourComplete.DispositionBank.append coveredRowsAt024To036 (PairBaseFourComplete.DispositionBank.append coveredRowsAt036To048 (PairBaseFourComplete.DispositionBank.append coveredRowsAt048To060 (PairBaseFourComplete.DispositionBank.append coveredRowsAt060To072 (PairBaseFourComplete.DispositionBank.append coveredRowsAt072To084 (PairBaseFourComplete.DispositionBank.append coveredRowsAt084To096 (PairBaseFourComplete.DispositionBank.append coveredRowsAt096To108 (PairBaseFourComplete.DispositionBank.append coveredRowsAt108To120 (PairBaseFourComplete.DispositionBank.append coveredRowsAt120To132 (PairBaseFourComplete.DispositionBank.append coveredRowsAt132To133 (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

theorem excludes_first_loss_at_actual_three_relation_base
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {lower : Fin 5 → Nat} (valid : BeatFreeMaximalAttachment 6 5 base lower)
    (order : StrictOrder 11 (maximalAttachmentRows 6 5 base lower))
    (labels : CategoryOrder order ≃o t) (clean : NoBeat t) (tall : ¬ HeightLEOne t) : False := by
  obtain ⟨_, model, listed, matched⟩ := covers_attachment valid order labels clean tall
  rcases all_original_model_dispositions listed with ⟨cover⟩ | ⟨deny⟩
  · have covered : FirstCoverRows [model] := by
      intro candidate member order
      have same := List.mem_singleton.mp member
      subst candidate
      exact cover order
    exact missing (first_cover_of_matched_actual_survivor path covered List.mem_cons_self matched)
  · exact excludes_matched_mixed_survivor weak first path matched deny

#print axioms all_original_model_dispositions
#print axioms excludes_first_loss_at_actual_three_relation_base

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
