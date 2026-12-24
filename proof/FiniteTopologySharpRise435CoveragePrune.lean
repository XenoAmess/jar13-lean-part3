module

public import FiniteTopologySharpRise435GeometryMaskCheck

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

def unionMasks : Rows → Nat
  | [] => 0
  | mask :: rest => mask ||| unionMasks rest

theorem testBit_eq_false_of_unionMasks {masks : Rows} {i : Nat}
    (absent : (unionMasks masks).testBit i = false) {mask : Nat} (listed : mask ∈ masks) :
    mask.testBit i = false := by
  induction masks with
  | nil => simp at listed
  | cons head tail ih =>
    have parts := Bool.or_eq_false_iff.mp (by simpa only [unionMasks, Nat.testBit_or] using absent)
    rcases List.mem_cons.mp listed with rfl | listed
    · exact parts.1
    · exact ih parts.2 listed

theorem missed_bit_of_faceSubset {width mask : Nat}
    (failed : faceSubset (2 ^ width - 1) mask = false) :
    ∃ i < width, mask.testBit i = false := by
  by_contra! all
  have checked : faceSubset (2 ^ width - 1) mask = true := faceSubset_iff.mpr fun i bounded => by
    have small : i < width := by
      simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using bounded
    exact Bool.eq_true_of_not_eq_false (all i small)
  rw [failed] at checked
  contradiction

theorem twiceCovered_false_of_missed_bit {width i : Nat} {covered : Nat × Nat}
    (small : i < width) (absent : covered.2.testBit i = false) :
    twiceCovered width covered = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  have bit : (2 ^ width - 1).testBit i = true := by simp [Nat.testBit_two_pow_sub_one, small]
  have impossible := faceSubset_iff.mp checked i bit
  rw [absent] at impossible
  contradiction

theorem fold_addCoverage_missed {rest : Rows} {covered : Nat × Nat} {i : Nat}
    (absent : covered.2.testBit i = false)
    (futureAbsent : ∀ mask ∈ rest, mask.testBit i = false) :
    (rest.foldl addCoverage covered).2.testBit i = false := by
  induction rest generalizing covered with
  | nil => exact absent
  | cons next rest ih =>
    apply ih
    · have nextAbsent := futureAbsent next List.mem_cons_self
      simp [addCoverage, Nat.testBit_or, Nat.testBit_and, absent, nextAbsent]
    · exact fun mask listed => futureAbsent mask (List.mem_cons_of_mem next listed)

/-- A vertex needs two maximal extensions. A remaining tail cannot supply a
missing bit absent from every possible next mask, or two copies in one step. -/
def canReachTwiceCoverage (width remaining : Nat) (options : Rows) (covered : Nat × Nat) : Bool :=
  faceSubset (2 ^ width - 1) (covered.2 ||| unionMasks options) &&
    (if remaining == 1 then faceSubset (2 ^ width - 1) (covered.2 ||| covered.1) else true)

theorem twiceCovered_false_of_cannot_reach {width remaining : Nat} {options rest : Rows}
    {covered : Nat × Nat} (impossible : canReachTwiceCoverage width remaining options covered = false)
    (count : rest.length = remaining) (listed : ∀ mask ∈ rest, mask ∈ options) :
    twiceCovered width (rest.foldl addCoverage covered) = false := by
  rcases Bool.and_eq_false_iff.mp impossible with unionFail | oneFail
  · obtain ⟨i, small, absent⟩ := missed_bit_of_faceSubset unionFail
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at absent
    exact twiceCovered_false_of_missed_bit small (fold_addCoverage_missed absent.1
      fun mask present => testBit_eq_false_of_unionMasks absent.2 (listed mask present))
  · have one : remaining = 1 := by
      by_contra different
      simp [different] at oneFail
    have invalid : faceSubset (2 ^ width - 1) (covered.2 ||| covered.1) = false := by
      simpa [one] using oneFail
    obtain ⟨i, small, absent⟩ := missed_bit_of_faceSubset invalid
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at absent
    obtain ⟨mask, rfl⟩ := List.length_eq_one_iff.mp (count.trans one)
    apply twiceCovered_false_of_missed_bit small
    simp [addCoverage, Nat.testBit_or, Nat.testBit_and, absent.1, absent.2]

theorem scanFiltered_of_all_possible_leaves {cache : Array Bool} {n : Nat} {options prior : Rows}
    {test : Rows → Bool}
    (good : ∀ rest, rest.length = n → (∀ mask ∈ rest, mask ∈ options) →
      test (prior.reverse ++ rest) = true) :
    scanFiltered cache n options prior test = true := by
  induction n generalizing options prior with
  | zero =>
    simpa only [scanFiltered, List.append_nil] using good [] rfl (by simp)
  | succ n ih =>
    apply List.all_eq_true.mpr
    intro next listed
    apply ih
    intro rest sized admissible
    have result := good (next :: rest) (by simp [sized]) (by
      intro mask available
      rcases List.mem_cons.mp available with rfl | more
      · exact listed
      · exact (List.mem_filter.mp (admissible mask more)).1)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using result

/-- The cached coverage state is updated while descending the upper masks.
The earlier feasibility test discards only tails that cannot cover twice. -/
def scanWithTwiceCoverage (cache : Array Bool) (width : Nat) (accept : Rows → Bool) :
    Nat → Rows → Rows → (Nat × Nat) → Bool
  | 0, _, prior, covered => !(twiceCovered width covered) || accept prior.reverse
  | n + 1, options, prior, covered =>
    if canReachTwiceCoverage width (n + 1) options covered then
      options.all fun next =>
        scanWithTwiceCoverage cache width accept n
          (options.filter fun mask => decide (next ≤ mask) && compatible cache next mask)
          (next :: prior) (addCoverage covered next)
    else true

theorem scanWithTwiceCoverage_eq (cache : Array Bool) (width n : Nat)
    (options prior : Rows) (accept : Rows → Bool) :
    scanWithTwiceCoverage cache width accept n options prior (prior.reverse.foldl addCoverage (0, 0)) =
      scanFiltered cache n options prior (fun full => !(twiceCovered width (full.foldl addCoverage (0, 0))) || accept full) := by
  induction n generalizing options prior with
  | zero => simp [scanWithTwiceCoverage, scanFiltered]
  | succ n ih =>
    simp only [scanWithTwiceCoverage]
    split
    · rw [scanFiltered]
      congr 1
      funext next
      simpa only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        ih (options.filter fun mask => decide (next ≤ mask) && compatible cache next mask) (next :: prior)
    · rename_i rejected
      symm
      apply scanFiltered_of_all_possible_leaves
      intro rest count listed
      rw [List.foldl_append]
      have impossible := Bool.eq_false_iff.mpr rejected
      rw [twiceCovered_false_of_cannot_reach impossible count listed]
      rfl

def filteredBlockTailCheckPruned (k m b tail : Nat) (bank : RelabelBank)
    (initial : Rows) (cache : Array Bool) (state : FilteredScanState) : Bool :=
  scanWithTwiceCoverage cache (k+m) (fun upper =>
    let above := transposeRows (initial ++ upper)
    !(noPrincipalUpper (k+m+b) above) || matchPreparedByMasks (k+m+b) bank (prepare k m initial) upper above)
    tail state.available state.reversePrefix (state.reversePrefix.reverse.foldl addCoverage (0, 0))

theorem filteredBlockTailCheck_from_pruned {k m b tail : Nat} {bank : RelabelBank}
    {initial : Rows} {cache : Array Bool} {state : FilteredScanState}
    (exactCache : commonCache initial = cache)
    (checked : filteredBlockTailCheckPruned k m b tail bank initial cache state = true) :
    filteredBlockTailCheck k m b tail bank initial state = true := by
  apply filteredBlockTailCheck_from_masks exactCache
  unfold filteredBlockTailCheckPruned at checked
  rw [scanWithTwiceCoverage_eq] at checked
  exact checked

#print axioms filteredBlockTailCheck_from_pruned

end FiniteTopology.SortedLayerCatalogue
