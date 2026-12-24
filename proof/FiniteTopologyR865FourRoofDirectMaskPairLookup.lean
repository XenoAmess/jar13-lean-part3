module

public import FiniteTopologyR865FourRoofDirectPairKeyLookup
import all FiniteTopologyR865FourRoofDirectPairKeyLookup
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.MaximalCensusReferee

open private allFourRoofAttachmentsInPairRange_mono from FiniteTopologyR865FourRoofDirectPairKeyLookup

/-- A check of the recorded original rows on one key interval yields the original
four-roof coverage statement for the same interval. -/
theorem checkFourRoofPairRange_of_mask_lookup {n first stop : Nat} {base : Rows}
    {bank : WideRoofRowLookup}
    (checked : allFourRoofAttachmentsInPairRange n first stop base
      (fun row => !(tallRow (n + 4) row && cleanRow (n + 4) row) || bank.check row) = true) :
    checkWideRoofPairRange n 4 first stop #[base] bank.targets = true := by
  have original := allFourRoofAttachmentsInPairRange_mono
    (original := fun row => !(tallRow (n + 4) row && cleanRow (n + 4) row) ||
      (Std.HashSet.ofList bank.targets).contains row) (fun row accept => by
        simp only [Bool.or_eq_true] at accept ⊢
        obtain skipped | covered := accept
        · exact Or.inl skipped
        · right
          simpa only [Std.HashSet.contains_ofList] using List.contains_iff_mem.mpr (bank.sound covered))
    checked
  unfold checkWideRoofPairRange
  apply Array.all_eq_true'.mpr
  intro candidate listed
  have same := Array.mem_singleton.mp listed
  subst candidate
  unfold checkPairRangeCandidate
  split
  next => simp only [original, Bool.or_true]
  next impossible => exact (impossible rfl).elim


#print axioms checkFourRoofPairRange_of_mask_lookup

end FiniteTopology.MaximalCensusReferee
