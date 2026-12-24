module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00460To00461
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00461To00462
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00462To00463
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00463To00465
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00465To00467
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00467To00469
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00469To00471
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00471To00473
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00473To00476
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00476To00586
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00586To00588
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00588To00590

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt036To048 : List RoutedRange := [
  ⟨PairBaseThreeAt00460To00461.part, PairBaseThreeAt00460To00461.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00460To00461.indexed_routes⟩,
  ⟨PairBaseThreeAt00461To00462.part, PairBaseThreeAt00461To00462.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00461To00462.indexed_routes⟩,
  ⟨PairBaseThreeAt00462To00463.part, PairBaseThreeAt00462To00463.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00462To00463.indexed_routes⟩,
  ⟨PairBaseThreeAt00463To00465.part, PairBaseThreeAt00463To00465.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00463To00465.indexed_routes⟩,
  ⟨PairBaseThreeAt00465To00467.part, PairBaseThreeAt00465To00467.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00465To00467.indexed_routes⟩,
  ⟨PairBaseThreeAt00467To00469.part, PairBaseThreeAt00467To00469.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00467To00469.indexed_routes⟩,
  ⟨PairBaseThreeAt00469To00471.part, PairBaseThreeAt00469To00471.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00469To00471.indexed_routes⟩,
  ⟨PairBaseThreeAt00471To00473.part, PairBaseThreeAt00471To00473.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00471To00473.indexed_routes⟩,
  ⟨PairBaseThreeAt00473To00476.part, PairBaseThreeAt00473To00476.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00473To00476.indexed_routes⟩,
  ⟨PairBaseThreeAt00476To00586.part, PairBaseThreeAt00476To00586.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00476To00586.indexed_routes⟩,
  ⟨PairBaseThreeAt00586To00588.part, PairBaseThreeAt00586To00588.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00586To00588.indexed_routes⟩,
  ⟨PairBaseThreeAt00588To00590.part, PairBaseThreeAt00588To00590.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00588To00590.indexed_routes⟩]

theorem coveredRowsAt036To048 : PairBaseFourComplete.DispositionBank (RowsAt036To048.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00460To00461.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00461To00462.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00462To00463.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00463To00465.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00465To00467.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00467To00469.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00469To00471.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00471To00473.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00473To00476.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00476To00586.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00586To00588.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00588To00590.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt036To048, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00460To00461.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00461To00462.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00462To00463.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00463To00465.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00465To00467.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00467To00469.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00469To00471.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00471To00473.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00473To00476.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00476To00586.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00586To00588.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00588To00590.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt036To048

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
