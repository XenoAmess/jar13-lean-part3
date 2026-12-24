module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00395To00396
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00396To00398
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00398To00399
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00399To00402
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00402To00405
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00405To00408
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00408To00411
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00411To00455
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00455To00457
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00457To00458
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00458To00459
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00459To00460

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt024To036 : List RoutedRange := [
  ⟨PairBaseThreeAt00395To00396.part, PairBaseThreeAt00395To00396.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00395To00396.indexed_routes⟩,
  ⟨PairBaseThreeAt00396To00398.part, PairBaseThreeAt00396To00398.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00396To00398.indexed_routes⟩,
  ⟨PairBaseThreeAt00398To00399.part, PairBaseThreeAt00398To00399.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00398To00399.indexed_routes⟩,
  ⟨PairBaseThreeAt00399To00402.part, PairBaseThreeAt00399To00402.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00399To00402.indexed_routes⟩,
  ⟨PairBaseThreeAt00402To00405.part, PairBaseThreeAt00402To00405.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00402To00405.indexed_routes⟩,
  ⟨PairBaseThreeAt00405To00408.part, PairBaseThreeAt00405To00408.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00405To00408.indexed_routes⟩,
  ⟨PairBaseThreeAt00408To00411.part, PairBaseThreeAt00408To00411.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00408To00411.indexed_routes⟩,
  ⟨PairBaseThreeAt00411To00455.part, PairBaseThreeAt00411To00455.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00411To00455.indexed_routes⟩,
  ⟨PairBaseThreeAt00455To00457.part, PairBaseThreeAt00455To00457.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00455To00457.indexed_routes⟩,
  ⟨PairBaseThreeAt00457To00458.part, PairBaseThreeAt00457To00458.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00457To00458.indexed_routes⟩,
  ⟨PairBaseThreeAt00458To00459.part, PairBaseThreeAt00458To00459.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00458To00459.indexed_routes⟩,
  ⟨PairBaseThreeAt00459To00460.part, PairBaseThreeAt00459To00460.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00459To00460.indexed_routes⟩]

theorem coveredRowsAt024To036 : PairBaseFourComplete.DispositionBank (RowsAt024To036.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00395To00396.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00396To00398.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00398To00399.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00399To00402.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00402To00405.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00405To00408.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00408To00411.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00411To00455.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00455To00457.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00457To00458.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00458To00459.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00459To00460.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt024To036, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00395To00396.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00396To00398.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00398To00399.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00399To00402.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00402To00405.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00405To00408.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00408To00411.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00411To00455.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00455To00457.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00457To00458.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00458To00459.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00459To00460.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt024To036

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
