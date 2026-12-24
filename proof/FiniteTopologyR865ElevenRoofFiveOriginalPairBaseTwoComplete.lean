module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges000To014
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges014To028
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges028To042
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges042To056
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges056To070
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges070To084
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges084To098
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges098To112
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges112To126
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges126To140
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges140To154
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges154To168
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges168To182
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges182To196
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges196To202
import all FiniteTopologyLSWideRoofPairRangeCoverage
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def ranges : List RoutedRange :=
  Ranges000To014 ++ Ranges014To028 ++ Ranges028To042 ++ Ranges042To056 ++ Ranges056To070 ++ Ranges070To084 ++ Ranges084To098 ++ Ranges098To112 ++ Ranges112To126 ++ Ranges126To140 ++ Ranges140To154 ++ Ranges154To168 ++ Ranges168To182 ++ Ranges182To196 ++ Ranges196To202

theorem complete_pair_keys :
    roofIntervalsCover (fun part : RoutedRange => part.part.first) (fun part => part.part.stop)
      4096 0 ranges = true := by
  decide +kernel

theorem original_candidate_count :
    (ranges.flatMap (fun part => part.part.targets)).length = 62918 := by
  simp only [ranges, List.flatMap_append, List.length_append, Ranges000To014_count, Ranges014To028_count, Ranges028To042_count, Ranges042To056_count, Ranges056To070_count, Ranges070To084_count, Ranges084To098_count, Ranges098To112_count, Ranges112To126_count, Ranges126To140_count, Ranges140To154_count, Ranges154To168_count, Ranges168To182_count, Ranges182To196_count, Ranges196To202_count]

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

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
