module

public import FiniteTopologyR865WideRoofRowLookup

@[expose] public section

namespace FiniteTopology.MaximalCensusReferee

/-- Only inspect first pairs whose numeric key belongs to the current
interval. The remaining three attachments use the original checks. -/
def allFiveRoofAttachmentsByKey (n first stop : Nat) (base : Rows)
    (accept : Rows → Bool) : Bool :=
  let masks := maximalAttachmentMasks n base
  (List.range' first (stop - first)).all fun key =>
    let a := key / 2^n
    let b := key % 2^n
    !(masks.contains a && masks.contains b && decide (a ≤ b)) ||
      masks.all fun c =>
      !(decide (b ≤ c)) ||
        masks.all fun d =>
        !(decide (c ≤ d) && attachmentUnionCovers n (a ||| b ||| c ||| d)) ||
          masks.all fun e =>
          !(decide (d ≤ e) && attachmentUnionCovers n (b ||| c ||| d ||| e) &&
            attachmentUnionCovers n (a ||| c ||| d ||| e) &&
            attachmentUnionCovers n (a ||| b ||| d ||| e) &&
            attachmentUnionCovers n (a ||| b ||| c ||| e)) ||
            accept (maximalAttachmentRows n 5 base (![a,b,c,d,e]))

theorem allFiveRoofAttachmentsInPairRange_of_key_check {n first stop : Nat}
    {base : Rows} {accept : Rows → Bool}
    (checked : allFiveRoofAttachmentsByKey n first stop base accept = true) :
    allFiveRoofAttachmentsInPairRange n first stop base accept = true := by
  unfold allFiveRoofAttachmentsInPairRange
  dsimp only
  apply List.all_eq_true.mpr
  intro a aMem
  apply List.all_eq_true.mpr
  intro b bMem
  by_cases sorted : a ≤ b
  · by_cases inside : first ≤ roofPairKey n a b ∧ roofPairKey n a b < stop
    · have keyMem : roofPairKey n a b ∈ List.range' first (stop - first) :=
        List.mem_range'_1.mpr ⟨inside.1, by omega⟩
      have bBound : b < 2^n := List.mem_range.mp (List.mem_filter.mp bMem).1
      have basePos : 0 < 2^n := by positivity
      have hi : roofPairKey n a b / 2^n = a := by
        rw [roofPairKey, Nat.mul_comm a, Nat.mul_add_div basePos, Nat.div_eq_of_lt bBound,
          Nat.add_zero]
      have lo : roofPairKey n a b % 2^n = b :=
        Nat.mul_add_mod_of_lt bBound
      unfold allFiveRoofAttachmentsByKey at checked
      dsimp only at checked
      have tail := List.all_eq_true.mp checked (roofPairKey n a b) keyMem
      have firstAdmitted := List.contains_iff_mem.mpr aMem
      have secondAdmitted := List.contains_iff_mem.mpr bMem
      simp only [roofPairRange, decide_eq_true inside, decide_eq_true sorted, Bool.and_true,
        Bool.not_true, Bool.false_or]
      simpa only [hi, lo, firstAdmitted, secondAdmitted, decide_eq_true sorted, Bool.and_true,
        Bool.not_true, Bool.false_or] using tail
    · simp only [roofPairRange, decide_eq_false inside, Bool.and_false, Bool.not_false, Bool.true_or]
  · simp only [decide_eq_false sorted, Bool.false_and, Bool.not_false, Bool.true_or]

/-- A key-local computation yields the original geometry checker statement
and does not alter the original route word or row list. -/
theorem checkFiveRoofPairRange_of_key_lookup {n first stop : Nat} {base : Rows}
    {bank : WideRoofRowLookup}
    (checked : allFiveRoofAttachmentsByKey n first stop base
      (fun row => !(tallRow (n + 5) row && cleanRow (n + 5) row) || bank.check row) = true) :
    checkWideRoofPairRange n 5 first stop #[base] bank.targets = true :=
  checkFiveRoofPairRange_of_lookup (allFiveRoofAttachmentsInPairRange_of_key_check checked)

#print axioms allFiveRoofAttachmentsInPairRange_of_key_check
#print axioms checkFiveRoofPairRange_of_key_lookup

end FiniteTopology.MaximalCensusReferee

