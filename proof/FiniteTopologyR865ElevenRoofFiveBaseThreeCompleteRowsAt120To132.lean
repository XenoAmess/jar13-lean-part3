module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01370To01374
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01374To01432
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01432To01435
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01435To01495
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01495To01497
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01497To01500
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01500To01563
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01563To01627
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01627To01691
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01691To01756
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01756To01822
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01822To01951

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt120To132 : List RoutedRange := [
  ⟨PairBaseThreeAt01370To01374.part, PairBaseThreeAt01370To01374.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01370To01374.indexed_routes⟩,
  ⟨PairBaseThreeAt01374To01432.part, PairBaseThreeAt01374To01432.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01374To01432.indexed_routes⟩,
  ⟨PairBaseThreeAt01432To01435.part, PairBaseThreeAt01432To01435.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01432To01435.indexed_routes⟩,
  ⟨PairBaseThreeAt01435To01495.part, PairBaseThreeAt01435To01495.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01435To01495.indexed_routes⟩,
  ⟨PairBaseThreeAt01495To01497.part, PairBaseThreeAt01495To01497.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01495To01497.indexed_routes⟩,
  ⟨PairBaseThreeAt01497To01500.part, PairBaseThreeAt01497To01500.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01497To01500.indexed_routes⟩,
  ⟨PairBaseThreeAt01500To01563.part, PairBaseThreeAt01500To01563.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01500To01563.indexed_routes⟩,
  ⟨PairBaseThreeAt01563To01627.part, PairBaseThreeAt01563To01627.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01563To01627.indexed_routes⟩,
  ⟨PairBaseThreeAt01627To01691.part, PairBaseThreeAt01627To01691.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01627To01691.indexed_routes⟩,
  ⟨PairBaseThreeAt01691To01756.part, PairBaseThreeAt01691To01756.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01691To01756.indexed_routes⟩,
  ⟨PairBaseThreeAt01756To01822.part, PairBaseThreeAt01756To01822.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01756To01822.indexed_routes⟩,
  ⟨PairBaseThreeAt01822To01951.part, PairBaseThreeAt01822To01951.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01822To01951.indexed_routes⟩]

theorem coveredRowsAt120To132 : PairBaseFourComplete.DispositionBank (RowsAt120To132.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt01370To01374.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01374To01432.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01432To01435.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01435To01495.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01495To01497.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01497To01500.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01500To01563.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01563To01627.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01627To01691.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01691To01756.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01756To01822.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01822To01951.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt120To132, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01370To01374.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01374To01432.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01432To01435.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01435To01495.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01495To01497.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01497To01500.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01500To01563.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01563To01627.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01627To01691.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01691To01756.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01756To01822.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01822To01951.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt120To132

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
