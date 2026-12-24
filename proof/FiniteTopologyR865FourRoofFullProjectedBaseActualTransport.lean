module

public import FiniteTopologyR865ElevenRoofFourFullOriginalProjectedBase0115
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes
import all FiniteTopologyLSWideRoofPairRangeCoverage
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase

open Topology ObstructionStructure MaximalCensusReferee R865TallRoofPermutationRoute
open private accepted_wide_pair_range from FiniteTopologyLSWideRoofPairRangeCoverage

universe u

/-- A checked full pair interval over one projected base supplies an indexed
archive model of every tall, beat-free actual attachment over that base. -/
theorem covered_actual_attachment_of_full_interval
    {Q : Type u} [PartialOrder Q] {base : Rows}
    (part : WideRoofPairRange 7 4 #[base]) (completeStart : part.first = 0)
    (completeStop : part.stop = 2^7 * 2^7)
    {models : List (Nat × Rows)} (indexed : IndexedRoofRouting 11 part.targets models)
    {lower : Fin 4 → Nat} (valid : BeatFreeMaximalAttachment 7 4 base lower)
    (order : StrictOrder 11 (maximalAttachmentRows 7 4 base lower))
    (labels : CategoryOrder order ≃o Q)
    (bottom : 4 ≤ numericMinCount 7 base) (clean : NoBeat Q) (tall : ¬ HeightLEOne Q) :
    ∃ index row, (index, row) ∈ models ∧ TallRoofRelabeling.matches (n := 11) row Q := by
  have inside (two : 2 ≤ 4) :
      roofPairRange 7 part.first part.stop (lower ⟨0, by omega⟩) (lower ⟨1, by omega⟩) = true := by
    rw [completeStart, completeStop]
    exact decide_eq_true ⟨Nat.zero_le _, roofPairKey_lt (valid.bounded 0) (valid.bounded 1)⟩
  have tallRows : ¬ HeightLEOne (CategoryOrder order) := by
    intro shallow
    apply tall
    intro a b c ab bc
    exact shallow (labels.symm.strictMono ab) (labels.symm.strictMono bc)
  have chosen := accepted_wide_pair_range (k := 4) (Or.inl rfl) valid order bottom inside
    (tallRow_of_not_heightLEOne order tallRows)
    (cleanRow_of_noBeat order ((noBeat_orderIso_iff labels).mpr clean))
    (admitted := Std.HashSet.ofList part.targets)
    (Array.all_eq_true'.mp part.checked base (by simp))
  have present : maximalAttachmentRows 7 4 base lower ∈ part.targets :=
    List.contains_iff_mem.mp (by simpa only [Std.HashSet.contains_ofList] using chosen)
  obtain ⟨index, row, listed, matched⟩ := indexed present order
  exact ⟨index, row, listed, TallRoofRelabeling.matches_trans matched labels⟩

namespace Base0115

theorem covers_attachment {Q : Type u} [PartialOrder Q]
    {lower : Fin 4 → Nat} (valid : BeatFreeMaximalAttachment 7 4 base lower)
    (order : StrictOrder 11 (maximalAttachmentRows 7 4 base lower))
    (labels : CategoryOrder order ≃o Q)
    (bottom : 4 ≤ numericMinCount 7 base) (clean : NoBeat Q) (tall : ¬ HeightLEOne Q) :
    ∃ index row, (index, row) ∈ links.map (fun entry => (entry.1, entry.2.model)) ∧
      TallRoofRelabeling.matches (n := 11) row Q :=
  covered_actual_attachment_of_full_interval part rfl rfl indexed_routes valid order labels bottom clean tall

end Base0115

#print axioms covered_actual_attachment_of_full_interval
#print axioms Base0115.covers_attachment

end FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase
