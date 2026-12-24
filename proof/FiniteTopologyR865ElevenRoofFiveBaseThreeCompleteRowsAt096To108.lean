module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00924To00975
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00975To00977
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00977To00978
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00978To00979
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00979To00980
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00980To00981
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00981To00982
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00982To00984
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00984To00986
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00986To00989
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00989To01108
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01108To01111

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt096To108 : List RoutedRange := [
  ⟨PairBaseThreeAt00924To00975.part, PairBaseThreeAt00924To00975.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00924To00975.indexed_routes⟩,
  ⟨PairBaseThreeAt00975To00977.part, PairBaseThreeAt00975To00977.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00975To00977.indexed_routes⟩,
  ⟨PairBaseThreeAt00977To00978.part, PairBaseThreeAt00977To00978.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00977To00978.indexed_routes⟩,
  ⟨PairBaseThreeAt00978To00979.part, PairBaseThreeAt00978To00979.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00978To00979.indexed_routes⟩,
  ⟨PairBaseThreeAt00979To00980.part, PairBaseThreeAt00979To00980.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00979To00980.indexed_routes⟩,
  ⟨PairBaseThreeAt00980To00981.part, PairBaseThreeAt00980To00981.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00980To00981.indexed_routes⟩,
  ⟨PairBaseThreeAt00981To00982.part, PairBaseThreeAt00981To00982.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00981To00982.indexed_routes⟩,
  ⟨PairBaseThreeAt00982To00984.part, PairBaseThreeAt00982To00984.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00982To00984.indexed_routes⟩,
  ⟨PairBaseThreeAt00984To00986.part, PairBaseThreeAt00984To00986.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00984To00986.indexed_routes⟩,
  ⟨PairBaseThreeAt00986To00989.part, PairBaseThreeAt00986To00989.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00986To00989.indexed_routes⟩,
  ⟨PairBaseThreeAt00989To01108.part, PairBaseThreeAt00989To01108.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00989To01108.indexed_routes⟩,
  ⟨PairBaseThreeAt01108To01111.part, PairBaseThreeAt01108To01111.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01108To01111.indexed_routes⟩]

theorem coveredRowsAt096To108 : PairBaseFourComplete.DispositionBank (RowsAt096To108.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00924To00975.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00975To00977.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00977To00978.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00978To00979.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00979To00980.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00980To00981.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00981To00982.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00982To00984.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00984To00986.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00986To00989.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00989To01108.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01108To01111.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt096To108, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00924To00975.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00975To00977.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00977To00978.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00978To00979.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00979To00980.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00980To00981.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00981To00982.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00982To00984.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00984To00986.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00986To00989.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00989To01108.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01108To01111.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt096To108

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
