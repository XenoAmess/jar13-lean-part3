module

public import FiniteTopologyR865OriginalNoBeat13UnorderedPairSubtree
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks WeakDeletionLevelLayouts WeakDeletionMaskedBeat
open private WeakDeletionMaskedBeat.find_congr from FiniteTopologyLSWeakDeletionMaskedBeat

private theorem upper_on_of_agrees {r s : Rows} {live : List Nat} {x : Nat}
    (inLive : x ∈ live)
    (same : ∀ i ∈ live, ∀ j ∈ live, strict r i j = strict s i j)
    (beat : upperBeatWithin r live x = true) : upperBeatWithin s live x = true := by
  obtain ⟨y, hy, below, least⟩ := upperBeatWithin_iff.mp beat
  apply upperBeatWithin_iff.mpr
  refine ⟨y, hy, by simpa only [same x inLive y hy] using below, ?_⟩
  intro z hz xz
  have before : strict r x z = true := by simpa only [same x inLive z hz] using xz
  simpa only [same y hy z hz] using least z hz before

private theorem lower_on_of_agrees {r s : Rows} {live : List Nat} {x : Nat}
    (inLive : x ∈ live)
    (same : ∀ i ∈ live, ∀ j ∈ live, strict r i j = strict s i j)
    (beat : lowerBeatWithin r live x = true) : lowerBeatWithin s live x = true := by
  obtain ⟨y, hy, above, greatest⟩ := lowerBeatWithin_iff.mp beat
  apply lowerBeatWithin_iff.mpr
  refine ⟨y, hy, by simpa only [same y hy x inLive] using above, ?_⟩
  intro z hz zx
  have before : strict r z x = true := by simpa only [same z hz x inLive] using zx
  simpa only [same z hz y hy] using greatest z hz before

private theorem beat_on_of_agrees {r s : Rows} {live : List Nat} {x : Nat}
    (inLive : x ∈ live)
    (same : ∀ i ∈ live, ∀ j ∈ live, strict r i j = strict s i j) :
    beatWithin r live x = beatWithin s live x := by
  have rev : ∀ i ∈ live, ∀ j ∈ live, strict s i j = strict r i j :=
    fun i hi j hj => (same i hi j hj).symm
  have up : upperBeatWithin r live x = upperBeatWithin s live x :=
    Bool.eq_iff_iff.mpr ⟨upper_on_of_agrees inLive same, upper_on_of_agrees inLive rev⟩
  have down : lowerBeatWithin r live x = lowerBeatWithin s live x :=
    Bool.eq_iff_iff.mpr ⟨lower_on_of_agrees inLive same, lower_on_of_agrees inLive rev⟩
  simp only [beatWithin, up, down]

theorem original_greedy_contraction_of_agrees_on_live {r s : Rows}
    (fuel : Nat) (live : List Nat)
    (same : ∀ i ∈ live, ∀ j ∈ live, strict r i j = strict s i j) :
    greedyBeatContraction r fuel live = greedyBeatContraction s fuel live := by
  induction fuel generalizing live with
  | zero => rfl
  | succ fuel ih =>
    have finder : live.find? (beatWithin r live) = live.find? (beatWithin s live) :=
      find_congr live (fun _ hx => beat_on_of_agrees hx same)
    by_cases one : live.length = 1
    · simp only [greedyBeatContraction, one, if_true]
    · simp only [greedyBeatContraction, one, if_false, finder]
      cases found : live.find? (beatWithin s live) with
      | none => rfl
      | some x =>
        exact ih (live.erase x) (fun i hi j hj =>
          same i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj))

/-- A two-tip contraction uses the lower columns and the two selected tip columns.
    All other top columns may be replaced without changing its checked value. -/
theorem original_pair_contraction_uses_selected_columns
    {n boundary : Nat} {actual reduced : List Nat} (a b : Fin n)
    (same : ∀ j : Fin n, j.val < boundary ∨ j = a ∨ j = b →
      actual[j.val]?.getD 0 = reduced[j.val]?.getD 0)
    (belowA : actual[a.val]?.getD 0 < 2 ^ boundary)
    (belowB : actual[b.val]?.getD 0 < 2 ^ boundary) :
    let r := rowsFromLowerFast n actual
    let s := rowsFromLowerFast n reduced
    greedyBeatContraction r n ((List.range n).filter (pairFilter r a b)) =
      greedyBeatContraction s n ((List.range n).filter (pairFilter s a b)) := by
  dsimp only
  have edge (i j : Fin n) (whereTo : j.val < boundary ∨ j = a ∨ j = b) :
      strict (rowsFromLowerFast n actual) i.val j.val =
        strict (rowsFromLowerFast n reduced) i.val j.val := by
    simp only [rowsFromLowerFast_eq, strict_rowsFromLower, same j whereTo]
  have active : (List.range n).filter (pairFilter (rowsFromLowerFast n actual) a b) =
      (List.range n).filter (pairFilter (rowsFromLowerFast n reduced) a b) := by
    apply List.filter_congr
    intro v hv
    let i : Fin n := ⟨v, List.mem_range.mp hv⟩
    simp only [pairFilter]
    change ((i.val == a.val || strict (rowsFromLowerFast n actual) i.val a.val) ||
              (i.val == b.val || strict (rowsFromLowerFast n actual) i.val b.val)) =
           ((i.val == a.val || strict (rowsFromLowerFast n reduced) i.val a.val) ||
              (i.val == b.val || strict (rowsFromLowerFast n reduced) i.val b.val))
    rw [edge i a (Or.inr (Or.inl rfl)), edge i b (Or.inr (Or.inr rfl))]
  rw [← active]
  apply original_greedy_contraction_of_agrees_on_live
  intro v hv w hw
  let i : Fin n := ⟨v, List.mem_range.mp (List.mem_filter.mp hv).1⟩
  let j : Fin n := ⟨w, List.mem_range.mp (List.mem_filter.mp hw).1⟩
  change strict (rowsFromLowerFast n actual) i.val j.val =
    strict (rowsFromLowerFast n reduced) i.val j.val
  apply edge
  have belonging := (List.mem_filter.mp hw).2
  change pairFilter (rowsFromLowerFast n actual) a b j.val = true at belonging
  simp only [pairFilter, Bool.or_eq_true, beq_iff_eq, rowsFromLowerFast_eq, strict_rowsFromLower] at belonging
  rcases belonging with (atA | underA) | (atB | underB)
  · exact Or.inr (Or.inl (Fin.ext atA))
  · apply Or.inl
    by_contra! far
    rw [Nat.testBit_lt_two_pow (belowA.trans_le (Nat.pow_le_pow_right (by decide) far))] at underA
    contradiction
  · exact Or.inr (Or.inr (Fin.ext atB))
  · apply Or.inl
    by_contra! far
    rw [Nat.testBit_lt_two_pow (belowB.trans_le (Nat.pow_le_pow_right (by decide) far))] at underB
    contradiction

#print axioms original_greedy_contraction_of_agrees_on_live
#print axioms original_pair_contraction_uses_selected_columns

end FiniteTopology.WeakDeletionAddSixNoBeat
