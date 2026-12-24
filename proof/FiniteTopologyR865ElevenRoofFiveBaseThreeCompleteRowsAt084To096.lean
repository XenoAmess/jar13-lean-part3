module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00851To00853
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00853To00855
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00855To00858
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00858To00862
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00862To00911
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00911To00913
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00913To00914
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00914To00915
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00915To00917
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00917To00919
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00919To00921
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00921To00924

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt084To096 : List RoutedRange := [
  ⟨PairBaseThreeAt00851To00853.part, PairBaseThreeAt00851To00853.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00851To00853.indexed_routes⟩,
  ⟨PairBaseThreeAt00853To00855.part, PairBaseThreeAt00853To00855.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00853To00855.indexed_routes⟩,
  ⟨PairBaseThreeAt00855To00858.part, PairBaseThreeAt00855To00858.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00855To00858.indexed_routes⟩,
  ⟨PairBaseThreeAt00858To00862.part, PairBaseThreeAt00858To00862.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00858To00862.indexed_routes⟩,
  ⟨PairBaseThreeAt00862To00911.part, PairBaseThreeAt00862To00911.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00862To00911.indexed_routes⟩,
  ⟨PairBaseThreeAt00911To00913.part, PairBaseThreeAt00911To00913.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00911To00913.indexed_routes⟩,
  ⟨PairBaseThreeAt00913To00914.part, PairBaseThreeAt00913To00914.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00913To00914.indexed_routes⟩,
  ⟨PairBaseThreeAt00914To00915.part, PairBaseThreeAt00914To00915.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00914To00915.indexed_routes⟩,
  ⟨PairBaseThreeAt00915To00917.part, PairBaseThreeAt00915To00917.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00915To00917.indexed_routes⟩,
  ⟨PairBaseThreeAt00917To00919.part, PairBaseThreeAt00917To00919.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00917To00919.indexed_routes⟩,
  ⟨PairBaseThreeAt00919To00921.part, PairBaseThreeAt00919To00921.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00919To00921.indexed_routes⟩,
  ⟨PairBaseThreeAt00921To00924.part, PairBaseThreeAt00921To00924.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00921To00924.indexed_routes⟩]

theorem coveredRowsAt084To096 : PairBaseFourComplete.DispositionBank (RowsAt084To096.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00851To00853.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00853To00855.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00855To00858.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00858To00862.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00862To00911.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00911To00913.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00913To00914.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00914To00915.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00915To00917.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00917To00919.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00919To00921.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00921To00924.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt084To096, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00851To00853.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00853To00855.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00855To00858.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00858To00862.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00862To00911.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00911To00913.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00913To00914.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00914To00915.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00915To00917.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00917To00919.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00919To00921.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00921To00924.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt084To096

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
