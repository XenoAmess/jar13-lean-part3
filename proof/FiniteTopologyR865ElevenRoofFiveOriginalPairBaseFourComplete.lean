module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00000To00212
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00212To00333
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00333To00393
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00393To00404
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00404To00460
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00460To00473
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00473To00597
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00597To00657
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00657To00717
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00717To00731
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00731To00791
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00791To00854
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00854To00913
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeSmallPilot
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00914To00975
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00975To00976
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00976To00992
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00992To01236
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt01236To01367
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt01367To01499
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt01499To04096
import all FiniteTopologyLSWideRoofPairRangeCoverage
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def base : Rows := [0, 32, 32, 32, 32, 0]

structure RoutedRange where
  part : WideRoofPairRange 6 5 #[base]
  models : List (Nat × Rows)
  routes : IndexedRoofRouting 11 part.targets models

def ranges : List RoutedRange := [
  ⟨PairRangeAt00000To00212.part, PairRangeAt00000To00212.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00000To00212.indexed_routes⟩,
  ⟨PairRangeAt00212To00333.part, PairRangeAt00212To00333.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00212To00333.indexed_routes⟩,
  ⟨PairRangeAt00333To00393.part, PairRangeAt00333To00393.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00333To00393.indexed_routes⟩,
  ⟨PairRangeAt00393To00404.part, PairRangeAt00393To00404.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00393To00404.indexed_routes⟩,
  ⟨PairRangeAt00404To00460.part, PairRangeAt00404To00460.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00404To00460.indexed_routes⟩,
  ⟨PairRangeAt00460To00473.part, PairRangeAt00460To00473.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00460To00473.indexed_routes⟩,
  ⟨PairRangeAt00473To00597.part, PairRangeAt00473To00597.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00473To00597.indexed_routes⟩,
  ⟨PairRangeAt00597To00657.part, PairRangeAt00597To00657.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00597To00657.indexed_routes⟩,
  ⟨PairRangeAt00657To00717.part, PairRangeAt00657To00717.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00657To00717.indexed_routes⟩,
  ⟨PairRangeAt00717To00731.part, PairRangeAt00717To00731.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00717To00731.indexed_routes⟩,
  ⟨PairRangeAt00731To00791.part, PairRangeAt00731To00791.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00731To00791.indexed_routes⟩,
  ⟨PairRangeAt00791To00854.part, PairRangeAt00791To00854.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00791To00854.indexed_routes⟩,
  ⟨PairRangeAt00854To00913.part, PairRangeAt00854To00913.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00854To00913.indexed_routes⟩,
  ⟨PairRangeSmallPilot.part, PairRangeSmallPilot.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeSmallPilot.indexed_routes⟩,
  ⟨PairRangeAt00914To00975.part, PairRangeAt00914To00975.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00914To00975.indexed_routes⟩,
  ⟨PairRangeAt00975To00976.part, PairRangeAt00975To00976.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00975To00976.indexed_routes⟩,
  ⟨PairRangeAt00976To00992.part, PairRangeAt00976To00992.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00976To00992.indexed_routes⟩,
  ⟨PairRangeAt00992To01236.part, PairRangeAt00992To01236.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt00992To01236.indexed_routes⟩,
  ⟨PairRangeAt01236To01367.part, PairRangeAt01236To01367.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt01236To01367.indexed_routes⟩,
  ⟨PairRangeAt01367To01499.part, PairRangeAt01367To01499.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt01367To01499.indexed_routes⟩,
  ⟨PairRangeAt01499To04096.part, PairRangeAt01499To04096.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairRangeAt01499To04096.indexed_routes⟩,
]

theorem complete_pair_keys :
    roofIntervalsCover (fun part : RoutedRange => part.part.first) (fun part => part.part.stop)
      4096 0 ranges = true := by
  decide +kernel

theorem original_candidate_count :
    (ranges.flatMap (fun part => part.part.targets)).length = 2393 := by
  simp only [ranges, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil,
    Nat.add_zero, Nat.reduceAdd, PairRangeAt00000To00212.target_count,
      PairRangeAt00212To00333.target_count,
      PairRangeAt00333To00393.target_count,
      PairRangeAt00393To00404.target_count,
      PairRangeAt00404To00460.target_count,
      PairRangeAt00460To00473.target_count,
      PairRangeAt00473To00597.target_count,
      PairRangeAt00597To00657.target_count,
      PairRangeAt00657To00717.target_count,
      PairRangeAt00717To00731.target_count,
      PairRangeAt00731To00791.target_count,
      PairRangeAt00791To00854.target_count,
      PairRangeAt00854To00913.target_count,
      PairRangeSmallPilot.target_count,
      PairRangeAt00914To00975.target_count,
      PairRangeAt00975To00976.target_count,
      PairRangeAt00976To00992.target_count,
      PairRangeAt00992To01236.target_count,
      PairRangeAt01236To01367.target_count,
      PairRangeAt01367To01499.target_count,
      PairRangeAt01499To04096.target_count]

/-- Every actual order presented by a clean tall maximal attachment to this
particular six-point base matches a listed original model. -/
theorem covers_attachment {P : Type u} [PartialOrder P] [Fintype P]
    {lower : Fin 5 → Nat}
    (valid : BeatFreeMaximalAttachment 6 5 base lower)
    (order : StrictOrder 11 (maximalAttachmentRows 6 5 base lower))
    (labels : CategoryOrder order ≃o P) (clean : NoBeat P) (tall : ¬ HeightLEOne P) :
    ∃ index model, (index, model) ∈ ranges.flatMap RoutedRange.models ∧
      TallRoofRelabeling.matches (n := 11) model P := by
  have keyBound : roofPairKey 6 (lower 0) (lower 1) < 4096 :=
    roofPairKey_lt (valid.bounded 0) (valid.bounded 1)
  obtain ⟨entry, present, keyLower, keyUpper⟩ :=
    roof_interval_of_member complete_pair_keys (Nat.zero_le _) keyBound
  have pairKey (_two : 2 ≤ 5) : roofPairRange 6 entry.part.first entry.part.stop
      (lower ⟨0, by decide⟩) (lower ⟨1, by decide⟩) = true :=
    decide_eq_true ⟨keyLower, keyUpper⟩
  letI : Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin 11))
  have rawTall : ¬ HeightLEOne (CategoryOrder order) := by
    intro shallow
    apply tall
    intro a b c ab bc
    exact shallow (labels.symm.strictMono ab) (labels.symm.strictMono bc)
  have baseMem : base ∈ (#[base] : Array Rows) := Array.mem_singleton_self base
  have accepted := accepted_wide_pair_range (by decide : 5 = 4 ∨ 5 = 5) valid order
    (by decide +kernel : 5 ≤ numericMinCount 6 base) pairKey
    (tallRow_of_not_heightLEOne order rawTall)
    (cleanRow_of_noBeat order ((noBeat_orderIso_iff labels).mpr clean))
    (Array.all_eq_true'.mp entry.part.checked base baseMem)
  have inLocal : maximalAttachmentRows 6 5 base lower ∈ entry.part.targets :=
    List.contains_iff_mem.mp (by simpa only [Std.HashSet.contains_ofList] using accepted)
  obtain ⟨index, model, inModels, matched⟩ := entry.routes inLocal order
  exact ⟨index, model, List.mem_flatMap.mpr ⟨entry, present, inModels⟩,
    TallRoofRelabeling.matches_trans matched labels⟩

#print axioms complete_pair_keys
#print axioms original_candidate_count
#print axioms covers_attachment

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete
