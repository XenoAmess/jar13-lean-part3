module

public import FiniteTopologyModernThirteenDeepSevenSameSevenPeakCoreBank

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

set_option maxHeartbeats 0

private theorem maskAt_prefix {n : Nat} (word : List Nat) (size : word.length = n)
    (fresh : Nat) (i : Fin n) : maskAt (word ++ [fresh]) i.castSucc = maskAt word i := by
  unfold maskAt
  rw [Fin.val_castSucc, List.getElem?_append_left (size.symm ▸ i.isLt)]

private theorem maskAt_final {n : Nat} (word : List Nat) (size : word.length = n)
    (fresh : Nat) : maskAt (word ++ [fresh]) (Fin.last n) = fresh := by
  unfold maskAt
  rw [Fin.val_last,List.getElem?_append_right (show word.length ≤ n from size.le),size,Nat.sub_self]
  rfl

theorem baseWords_bounds {n : Nat} {word : List Nat} (listed : word ∈ baseWords n) :
    word.length = n ∧ ∀ i : Fin n, maskAt word i < 2 ^ i.val := by
  induction n generalizing word with
  | zero =>
    have only : word = [] := by simpa [baseWords] using listed
    subst word
    exact ⟨rfl,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨initial,prior,suffix⟩ := List.mem_flatMap.mp listed
    obtain ⟨fresh,bounded,rfl⟩ := List.mem_map.mp suffix
    obtain ⟨size,each⟩ := ih prior
    refine ⟨by simp [size],?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => simpa [maskAt_final initial size fresh] using (List.mem_range.mp bounded)
    | cast i => simpa [maskAt_prefix initial size fresh i] using each i

private theorem triangular_prefix_strict {n : Nat} (word : List Nat) (size : word.length = n) (fresh : Nat)
    (i j : Fin n) :
    strict (triangularRows (n+1) (maskAt (word ++ [fresh]))) i.castSucc j.castSucc =
      strict (triangularRows n (maskAt word)) i j := by
  rw [triangularRows_strict,triangularRows_strict,maskAt_prefix word size fresh j,Fin.val_castSucc]

private theorem triangular_last_not_below {n : Nat} (word : List Nat) (size : word.length = n)
    (bounded : ∀ i : Fin n, maskAt word i < 2 ^ i.val) (fresh : Nat) (i : Fin n) :
    strict (triangularRows (n+1) (maskAt (word ++ [fresh]))) (Fin.last n) i.castSucc = false := by
  rw [triangularRows_strict,maskAt_prefix word size fresh i,Fin.val_last]
  exact Nat.testBit_lt_two_pow ((bounded i).trans_le (Nat.pow_le_pow_right (by decide) i.isLt.le))

private theorem prefix_base_gate {n : Nat} {word : List Nat} (listed : word ∈ baseWords n) (fresh : Nat)
    (valid : baseValid (n+1) (triangularRows (n+1) (maskAt (word ++ [fresh]))) = true)
    (noDown : baseHasNoDownBeat (n+1) (triangularRows (n+1) (maskAt (word ++ [fresh]))) = true) :
    word ∈ sparseBaseWords n := by
  obtain ⟨size,bounded⟩ := baseWords_bounds listed
  let large := triangularRows (n+1) (maskAt (word ++ [fresh]))
  let small := triangularRows n (maskAt word)
  have same (i j : Fin n) : strict large i.castSucc j.castSucc = strict small i j :=
    triangular_prefix_strict word size fresh i j
  have ord : StrictOrder (n+1) large := orderCheck_sound valid
  have pre : StrictOrder n small := by
    constructor
    · intro i
      exact (same i i).symm.trans (ord.irrefl i.castSucc)
    · intro i j k ij jk
      exact (same i k).symm.trans (ord.trans _ _ _ ((same i j).trans ij) ((same j k).trans jk))
  have short : baseHasNoDownBeat n small = true := by
    unfold baseHasNoDownBeat at noDown ⊢
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro j _
    by_cases predecessor : strict small j i = true
    · have matched : strict large j.castSucc i.castSucc = true := (same j i).trans predecessor
      have test := List.all_eq_true.mp
        (List.all_eq_true.mp noDown i.castSucc (List.mem_finRange i.castSucc))
        j.castSucc (List.mem_finRange j.castSucc)
      change (!(strict large j.castSucc i.castSucc) || (List.finRange (n+1)).any (fun k =>
        strict large k i.castSucc && !(k == j.castSucc || strict large k j.castSucc))) = true at test
      simp only [matched,Bool.not_true,Bool.false_or] at test
      obtain ⟨k,_,found⟩ := List.any_eq_true.mp test
      have strictBelow := (Bool.and_eq_true_iff.mp found).1
      have relevant := (Bool.and_eq_true_iff.mp found).2
      simp only [predecessor,Bool.not_true,Bool.false_or]
      cases k using Fin.lastCases with
      | last =>
        exact (Bool.false_ne_true ((triangular_last_not_below word size bounded fresh i).symm.trans strictBelow)).elim
      | cast k =>
        apply List.any_eq_true.mpr
        refine ⟨k,List.mem_finRange k,Bool.and_eq_true_iff.mpr ⟨(same k i).symm.trans strictBelow,?_⟩⟩
        have equal : (k.castSucc == j.castSucc) = (k == j) := by
          simp [Fin.castSucc_inj]
        simpa only [equal,same] using relevant
    · simp [Bool.eq_false_iff.mpr predecessor]
  exact List.mem_filter.mpr ⟨listed,Bool.and_eq_true_iff.mpr ⟨baseValid_of_strict pre,short⟩⟩

/-- Validate a predecessor word one point at a time. Prefixes with a down beat
point cannot extend to a base of a beat-free core. -/
def prefixSparseWords : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (prefixSparseWords n).flatMap fun word =>
    (((List.range (2^n)).map fun last => word ++ [last])).filter fun long =>
      let rows := triangularRows (n+1) (maskAt long)
      baseValid (n+1) rows && baseHasNoDownBeat (n+1) rows

theorem sparseBaseWords_mem_prefixSparseWords {n : Nat} {word : List Nat}
    (record : word ∈ sparseBaseWords n) : word ∈ prefixSparseWords n := by
  induction n generalizing word with
  | zero => exact (List.mem_filter.mp record).1
  | succ n ih =>
    obtain ⟨raw,gates⟩ := List.mem_filter.mp record
    obtain ⟨initial,prior,extension⟩ := List.mem_flatMap.mp raw
    obtain ⟨fresh,bound,rfl⟩ := List.mem_map.mp extension
    have facts := Bool.and_eq_true_iff.mp gates
    have kept := prefix_base_gate prior fresh facts.1 facts.2
    exact List.mem_flatMap.mpr ⟨initial,ih kept,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨fresh,bound,rfl⟩,gates⟩⟩

theorem prefixSparseWords_mem_sparseBaseWords {n : Nat} {word : List Nat}
    (record : word ∈ prefixSparseWords n) : word ∈ sparseBaseWords n := by
  induction n generalizing word with
  | zero =>
    have same : word = [] := by simpa [prefixSparseWords] using record
    subst word
    decide +kernel
  | succ n ih =>
    obtain ⟨prior,known,hasExtension⟩ := List.mem_flatMap.mp record
    obtain ⟨extension,checks⟩ := List.mem_filter.mp hasExtension
    obtain ⟨last,listed,rfl⟩ := List.mem_map.mp extension
    have before := (List.mem_filter.mp (ih known)).1
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨prior,before,List.mem_map.mpr ⟨last,listed,rfl⟩⟩,checks⟩
#print axioms baseWords_bounds
#print axioms sparseBaseWords_mem_prefixSparseWords
#print axioms prefixSparseWords_mem_sparseBaseWords

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
