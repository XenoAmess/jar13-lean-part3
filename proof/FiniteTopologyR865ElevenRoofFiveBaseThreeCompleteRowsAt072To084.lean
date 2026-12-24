module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00781To00783
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00783To00785
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00785To00787
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00787To00789
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00789To00791
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00791To00794
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00794To00845
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00845To00846
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00846To00847
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00847To00849
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00849To00850
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00850To00851

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt072To084 : List RoutedRange := [
  ⟨PairBaseThreeAt00781To00783.part, PairBaseThreeAt00781To00783.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00781To00783.indexed_routes⟩,
  ⟨PairBaseThreeAt00783To00785.part, PairBaseThreeAt00783To00785.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00783To00785.indexed_routes⟩,
  ⟨PairBaseThreeAt00785To00787.part, PairBaseThreeAt00785To00787.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00785To00787.indexed_routes⟩,
  ⟨PairBaseThreeAt00787To00789.part, PairBaseThreeAt00787To00789.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00787To00789.indexed_routes⟩,
  ⟨PairBaseThreeAt00789To00791.part, PairBaseThreeAt00789To00791.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00789To00791.indexed_routes⟩,
  ⟨PairBaseThreeAt00791To00794.part, PairBaseThreeAt00791To00794.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00791To00794.indexed_routes⟩,
  ⟨PairBaseThreeAt00794To00845.part, PairBaseThreeAt00794To00845.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00794To00845.indexed_routes⟩,
  ⟨PairBaseThreeAt00845To00846.part, PairBaseThreeAt00845To00846.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00845To00846.indexed_routes⟩,
  ⟨PairBaseThreeAt00846To00847.part, PairBaseThreeAt00846To00847.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00846To00847.indexed_routes⟩,
  ⟨PairBaseThreeAt00847To00849.part, PairBaseThreeAt00847To00849.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00847To00849.indexed_routes⟩,
  ⟨PairBaseThreeAt00849To00850.part, PairBaseThreeAt00849To00850.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00849To00850.indexed_routes⟩,
  ⟨PairBaseThreeAt00850To00851.part, PairBaseThreeAt00850To00851.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00850To00851.indexed_routes⟩]

theorem coveredRowsAt072To084 : PairBaseFourComplete.DispositionBank (RowsAt072To084.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00781To00783.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00783To00785.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00785To00787.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00787To00789.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00789To00791.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00791To00794.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00794To00845.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00845To00846.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00846To00847.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00847To00849.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00849To00850.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00850To00851.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt072To084, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00781To00783.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00783To00785.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00785To00787.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00787To00789.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00789To00791.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00791To00794.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00794To00845.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00845To00846.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00846To00847.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00847To00849.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00849To00850.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00850To00851.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt072To084

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
