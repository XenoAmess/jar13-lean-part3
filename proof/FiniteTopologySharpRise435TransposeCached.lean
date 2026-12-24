module

public import FiniteTopologySharpRise435DirectFirst

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

def appendSuccessors (rows : List (Nat × Nat)) (vertex mask : Nat) : Nat :=
  rows.foldl (fun s (m, i) => if m.testBit vertex then s ||| 2 ^ i else s) mask

theorem appendSuccessors_of_bit_absent {rows : List (Nat × Nat)} {vertex mask : Nat}
    (absent : ∀ entry ∈ rows, entry.1.testBit vertex = false) :
    appendSuccessors rows vertex mask = mask := by
  induction rows generalizing mask with
  | nil => rfl
  | cons entry tail ih =>
    have head := absent entry List.mem_cons_self
    simp only [appendSuccessors, List.foldl_cons, head, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun next member => absent next (List.mem_cons_of_mem _ member))

/-- Extend the cached transpose of the lower prefix by the upper incidences. -/
def transposeFromLower (initial upper cached : Rows) : Rows :=
  let width := initial.length
  if upper.all (· < 2 ^ width) then
    (List.range width).map (fun i => appendSuccessors (upper.zipIdx width) i (row cached i)) ++
      List.replicate upper.length 0
  else transposeRows (initial ++ upper)

theorem transposeFromLower_eq {initial upper cached : Rows}
    (cachedExact : transposeRows initial = cached)
    (initialWidths : ∀ mask ∈ initial, mask < 2 ^ initial.length) :
    transposeFromLower initial upper cached = transposeRows (initial ++ upper) := by
  dsimp only [transposeFromLower]
  split
  · rename_i upperMaskCheck
    apply List.ext_getElem (by simp [transposeRows])
    intro i left right
    have reference : (transposeRows (initial ++ upper))[i] =
        appendSuccessors ((initial ++ upper).zipIdx) i 0 := by
      simp [transposeRows, appendSuccessors]
    rw [reference]
    by_cases before : i < initial.length
    · rw [List.getElem_append_left (by simpa using before)]
      simp only [List.getElem_map, List.getElem_range, appendSuccessors, List.zipIdx_append, Nat.zero_add,
        List.foldl_append]
      have cachedRow : row cached i = appendSuccessors (initial.zipIdx) i 0 := by
        rw [← cachedExact]
        simp [row, transposeRows, appendSuccessors, List.getElem?_range before]
      rw [cachedRow]
      rfl
    · have after : initial.length ≤ i := Nat.le_of_not_gt before
      rw [List.getElem_append_right (by simpa using after), List.getElem_replicate]
      symm
      apply appendSuccessors_of_bit_absent
      intro entry indexed
      have original : entry.1 ∈ initial ++ upper := List.fst_mem_of_mem_zipIdx indexed
      have bounded : entry.1 < 2 ^ initial.length := by
        rcases List.mem_append.mp original with member | member
        · exact initialWidths _ member
        · exact of_decide_eq_true (List.all_eq_true.mp upperMaskCheck _ member)
      exact Nat.testBit_lt_two_pow
        (bounded.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) after))
  · rfl

def filteredBlockTailCheckDirectCached (width n tail : Nat) (bank : RelabelBank)
    (initial cached : Rows) (cache : Array Bool) (state : FilteredScanState) : Bool :=
  scanWithTwiceCoverage cache width (fun upper =>
    let above := transposeFromLower initial upper cached
    matchDirectByMasks n bank upper above || !(noPrincipalUpper n above))
    tail state.available state.reversePrefix (state.reversePrefix.reverse.foldl addCoverage (0, 0))

theorem filteredBlockTailCheck_from_cached_transpose {k m b tail : Nat} {bank : RelabelBank}
    {initial cached : Rows} {cache : Array Bool} {state : FilteredScanState}
    (exactCache : commonCache initial = cache)
    (cachedExact : transposeRows initial = cached)
    (initialWidths : initial.all (· < 2 ^ initial.length) = true)
    (checked : filteredBlockTailCheckDirectCached (k+m) (k+m+b) tail bank initial cached cache state = true) :
    filteredBlockTailCheck k m b tail bank initial state = true := by
  apply filteredBlockTailCheck_from_direct exactCache
  have derive (upper : Rows) :
      transposeFromLower initial upper cached = transposeRows (initial ++ upper) :=
    transposeFromLower_eq cachedExact (fun mask listed =>
      of_decide_eq_true (List.all_eq_true.mp initialWidths mask listed))
  simp only [filteredBlockTailCheckDirectCached, derive] at checked
  exact checked

#print axioms filteredBlockTailCheck_from_cached_transpose

end FiniteTopology.SortedLayerCatalogue
