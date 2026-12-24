module

public import FiniteTopologyR865ElevenRoofFivePairBaseFourModelBank
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00000To00212
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00212To00333
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00333To00393
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00393To00404
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00404To00460
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00460To00473
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00473To00597
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00597To00657
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00657To00717
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00717To00731
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00731To00791
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00791To00854
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00854To00913
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00913To00914
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00914To00975
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00975To00976
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00976To00992
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt00992To01236
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt01236To01367
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt01367To01499
public import FiniteTopologyR865ElevenRoofFivePairBaseFourDispositionAt01499To04096

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem all_original_model_dispositions :
    DispositionBank (ranges.flatMap RoutedRange.models) := by
  apply CertifiedModelTree.covers_models (tree := originalModelBank)
  simp only [ranges, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.true_and, Bool.and_true, certifiedAt00000To00212,
      certifiedAt00212To00333,
      certifiedAt00333To00393,
      certifiedAt00393To00404,
      certifiedAt00404To00460,
      certifiedAt00460To00473,
      certifiedAt00473To00597,
      certifiedAt00597To00657,
      certifiedAt00657To00717,
      certifiedAt00717To00731,
      certifiedAt00731To00791,
      certifiedAt00791To00854,
      certifiedAt00854To00913,
      certifiedAt00913To00914,
      certifiedAt00914To00975,
      certifiedAt00975To00976,
      certifiedAt00976To00992,
      certifiedAt00992To01236,
      certifiedAt01236To01367,
      certifiedAt01367To01499,
      certifiedAt01499To04096]

theorem excludes_first_loss_at_actual_four_relation_base
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {lower : Fin 5 → Nat} (valid : BeatFreeMaximalAttachment 6 5 base lower)
    (order : StrictOrder 11 (maximalAttachmentRows 6 5 base lower))
    (labels : CategoryOrder order ≃o t) (clean : NoBeat t) (tall : ¬ HeightLEOne t) :
    False :=
  excludes_first_loss_of_model_dispositions all_original_model_dispositions
    weak first missing path valid order labels clean tall

#print axioms all_original_model_dispositions
#print axioms excludes_first_loss_at_actual_four_relation_base

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete
