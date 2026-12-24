module

public import FiniteTopologyR865WideRoofRowLookup
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.MaximalCensusReferee

def allFourRoofAttachmentsByKey (n first stop : Nat) (base : Rows)
    (accept : Rows → Bool) : Bool :=
  let masks := maximalAttachmentMasks n base
  (List.range' first (stop - first)).all fun key =>
    let a := key / 2^n
    let b := key % 2^n
    !(masks.contains a && masks.contains b && decide (a ≤ b)) ||
      masks.all fun c =>
        !(decide (b ≤ c) && attachmentUnionCovers n (a ||| b ||| c)) ||
          masks.all fun d =>
            !(decide (c ≤ d) && attachmentUnionCovers n (b ||| c ||| d) &&
              attachmentUnionCovers n (a ||| c ||| d) &&
              attachmentUnionCovers n (a ||| b ||| d)) ||
              accept (maximalAttachmentRows n 4 base (![a,b,c,d]))

theorem allFourRoofAttachmentsInPairRange_of_key_check {n first stop : Nat}
    {base : Rows} {accept : Rows → Bool}
    (checked : allFourRoofAttachmentsByKey n first stop base accept = true) :
    allFourRoofAttachmentsInPairRange n first stop base accept = true := by
  unfold allFourRoofAttachmentsInPairRange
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
      unfold allFourRoofAttachmentsByKey at checked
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

private theorem allFourRoofAttachmentsInPairRange_mono {n first stop : Nat} {base : Rows}
    {fast original : Rows → Bool}
    (correct : ∀ row, fast row = true → original row = true)
    (checked : allFourRoofAttachmentsInPairRange n first stop base fast = true) :
    allFourRoofAttachmentsInPairRange n first stop base original = true := by
  simp only [allFourRoofAttachmentsInPairRange, List.all_eq_true, Bool.or_eq_true] at checked ⊢
  intro a ha b hb
  obtain skipB | goB := checked a ha b hb
  · exact Or.inl skipB
  · refine Or.inr ?_
    intro c hc
    obtain skipC | goC := goB c hc
    · exact Or.inl skipC
    · refine Or.inr ?_
      intro d hd
      obtain skipD | goD := goC d hd
      · exact Or.inl skipD
      · exact Or.inr (correct _ goD)

/-- A check of the recorded original rows on one key interval yields the original
four-roof coverage statement for the same interval. -/
theorem checkFourRoofPairRange_of_key_lookup {n first stop : Nat} {base : Rows}
    {bank : WideRoofRowLookup}
    (checked : allFourRoofAttachmentsByKey n first stop base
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
    (allFourRoofAttachmentsInPairRange_of_key_check checked)
  unfold checkWideRoofPairRange
  apply Array.all_eq_true'.mpr
  intro candidate listed
  have same := Array.mem_singleton.mp listed
  subst candidate
  unfold checkPairRangeCandidate
  split
  next => simp only [original, Bool.or_true]
  next impossible => exact (impossible rfl).elim

#print axioms allFourRoofAttachmentsInPairRange_of_key_check
#print axioms checkFourRoofPairRange_of_key_lookup

end FiniteTopology.MaximalCensusReferee
