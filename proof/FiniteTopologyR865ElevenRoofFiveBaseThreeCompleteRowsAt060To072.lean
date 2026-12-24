module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00663To00667
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00667To00715
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00715To00717
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00717To00718
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00718To00719
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00719To00721
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00721To00723
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00723To00725
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00725To00726
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00726To00728
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00728To00733
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00733To00781

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt060To072 : List RoutedRange := [
  ⟨PairBaseThreeAt00663To00667.part, PairBaseThreeAt00663To00667.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00663To00667.indexed_routes⟩,
  ⟨PairBaseThreeAt00667To00715.part, PairBaseThreeAt00667To00715.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00667To00715.indexed_routes⟩,
  ⟨PairBaseThreeAt00715To00717.part, PairBaseThreeAt00715To00717.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00715To00717.indexed_routes⟩,
  ⟨PairBaseThreeAt00717To00718.part, PairBaseThreeAt00717To00718.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00717To00718.indexed_routes⟩,
  ⟨PairBaseThreeAt00718To00719.part, PairBaseThreeAt00718To00719.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00718To00719.indexed_routes⟩,
  ⟨PairBaseThreeAt00719To00721.part, PairBaseThreeAt00719To00721.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00719To00721.indexed_routes⟩,
  ⟨PairBaseThreeAt00721To00723.part, PairBaseThreeAt00721To00723.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00721To00723.indexed_routes⟩,
  ⟨PairBaseThreeAt00723To00725.part, PairBaseThreeAt00723To00725.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00723To00725.indexed_routes⟩,
  ⟨PairBaseThreeAt00725To00726.part, PairBaseThreeAt00725To00726.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00725To00726.indexed_routes⟩,
  ⟨PairBaseThreeAt00726To00728.part, PairBaseThreeAt00726To00728.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00726To00728.indexed_routes⟩,
  ⟨PairBaseThreeAt00728To00733.part, PairBaseThreeAt00728To00733.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00728To00733.indexed_routes⟩,
  ⟨PairBaseThreeAt00733To00781.part, PairBaseThreeAt00733To00781.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00733To00781.indexed_routes⟩]

theorem coveredRowsAt060To072 : PairBaseFourComplete.DispositionBank (RowsAt060To072.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00663To00667.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00667To00715.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00715To00717.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00717To00718.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00718To00719.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00719To00721.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00721To00723.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00723To00725.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00725To00726.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00726To00728.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00728To00733.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00733To00781.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt060To072, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00663To00667.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00667To00715.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00715To00717.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00717To00718.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00718To00719.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00719To00721.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00721To00723.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00723To00725.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00725To00726.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00726To00728.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00728To00733.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00733To00781.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt060To072

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
