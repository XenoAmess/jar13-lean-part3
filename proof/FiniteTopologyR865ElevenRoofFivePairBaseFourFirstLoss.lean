module

public import FiniteTopologyR865ElevenRoofFiveKnownRoute
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseFourComplete

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete

open Topology MaximalCensusReferee
universe u

/-- At every old original model in this completed geometric branch a
first-cover or mixed-denial proof suffices to rule out actual first loss. -/
def DispositionBank (rows : List (Nat × Rows)) : Prop :=
  ∀ {index row}, (index, row) ∈ rows → ModelDisposition row

theorem DispositionBank.append {left right : List (Nat × Rows)}
    (leftReady : DispositionBank left) (rightReady : DispositionBank right) :
    DispositionBank (left ++ right) := by
  intro index row listed
  rcases List.mem_append.mp listed with earlier | later
  · exact leftReady earlier
  · exact rightReady later

theorem excludes_first_loss_of_model_dispositions
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (bank : DispositionBank (ranges.flatMap RoutedRange.models))
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {lower : Fin 5 → Nat} (valid : BeatFreeMaximalAttachment 6 5 base lower)
    (order : StrictOrder 11 (maximalAttachmentRows 6 5 base lower))
    (labels : CategoryOrder order ≃o t) (clean : NoBeat t) (tall : ¬ HeightLEOne t) :
    False := by
  obtain ⟨_, row, listed, matched⟩ := covers_attachment valid order labels clean tall
  rcases bank listed with ⟨cover⟩ | ⟨deny⟩
  · have covered : FirstCoverRows [row] := by
      intro candidate member order
      have identified := List.mem_singleton.mp member
      subst candidate
      exact cover order
    exact missing (first_cover_of_matched_actual_survivor path covered List.mem_cons_self matched)
  · exact excludes_matched_mixed_survivor weak first path matched deny

#print axioms DispositionBank.append
#print axioms excludes_first_loss_of_model_dispositions

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete
