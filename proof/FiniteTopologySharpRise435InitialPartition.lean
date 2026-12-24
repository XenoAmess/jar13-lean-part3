module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

/-- Enumerate valid continuations of one fixed lower prefix. -/
def extendWithoutDownBeat (base : Rows) : Nat → List Rows
  | 0 => [base]
  | more + 1 =>
    (extendWithoutDownBeat base more).flatMap fun prior =>
      ((List.range (2 ^ prior.length)).filter
        (fun mask => lowerClosed prior mask && nonprincipalLower prior mask)).map
        (fun mask => prior ++ [mask])

theorem mem_extendWithoutDownBeat_of_prefix {base rows : Rows} {more : Nat}
    (len : rows.length = base.length + more) (same : rows.take base.length = base)
    (legal : LowerEncoding rows) (nonprincipal : NoPrincipalLower rows) :
    rows ∈ extendWithoutDownBeat base more := by
  induction more generalizing rows with
  | zero =>
    have full : rows.take base.length = rows :=
      List.take_of_length_le (by omega)
    simp only [extendWithoutDownBeat, List.mem_singleton]
    exact full.symm.trans same
  | succ more ih =>
    cases rows using List.reverseRecOn with
    | nil => simp at len
    | append_singleton prior mask =>
      have before : prior.length = base.length + more := by
        simp only [List.length_append, List.length_singleton] at len
        omega
      rw [List.take_append_of_le_length (by omega : base.length ≤ prior.length)] at same
      obtain ⟨priorLegal, bounded, closed⟩ := lowerEncoding_snoc_iff.mp legal
      obtain ⟨priorNonprincipal, nonprincipalLast⟩ := noPrincipalLower_snoc_iff.mp nonprincipal
      simp only [extendWithoutDownBeat, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, Bool.and_eq_true]
      exact ⟨prior, ih before same priorLegal priorNonprincipal, mask,
        ⟨bounded, closed, nonprincipalLast⟩, rfl⟩


/-- Partition the lower blocks by the first middle mask, which has sixteen
possible values. A principal first mask already produces a down beat point. -/
def initial435WithFirstMiddleMask (mask : Nat) : List Rows :=
  if nonprincipalLower [0, 0, 0, 0] mask then
    (extendWithoutDownBeat [0, 0, 0, 0, mask] 2).filter fun rows =>
      initialMinima 4 rows && minimumColumnsSorted 4 3 rows
  else []

theorem mem_initial435WithFirstMiddleMask {rows : Rows}
    (present : rows ∈ filteredPrunedSupportInitials 4 3) :
    row rows 4 < 16 ∧ rows ∈ initial435WithFirstMiddleMask (row rows 4) := by
  obtain ⟨listed, checks⟩ := List.mem_filter.mp present
  obtain ⟨len, legal, nonprincipal⟩ := mem_withoutDownBeat_iff.mp listed
  have minima := (Bool.and_eq_true_iff.mp checks).1
  have zero (i : Nat) (hi : i < 4) : row rows i = 0 :=
    (of_decide_eq_true (List.all_eq_true.mp minima i (List.mem_range.mpr (by omega)))).2 hi
  have samePrefix : rows.take 5 = [0, 0, 0, 0, row rows 4] := by
    apply List.ext_getElem (by simp [len])
    intro i left right
    have bound : i < 5 := by simpa using right
    rw [List.getElem_take]
    have atRow : rows[i]'(by omega) = row rows i := by simp [row, List.getElem?_eq_getElem (by omega : i < rows.length)]
    rw [atRow]
    interval_cases i
    · simpa using zero 0 (by decide)
    · simpa using zero 1 (by decide)
    · simpa using zero 2 (by decide)
    · simpa using zero 3 (by decide)
    · rfl

  have firstNonprincipal : nonprincipalLower [0, 0, 0, 0] (row rows 4) = true := by
    apply nonprincipalLower_iff.mpr
    intro j hj
    have small : j < 4 := by simpa using hj
    have baseZero : row [0, 0, 0, 0] j = 0 := by
      interval_cases j <;> rfl
    simpa only [zero j small, baseZero] using nonprincipal 4 (by omega) j small
  refine ⟨(legal 4 (by omega)).1, ?_⟩
  rw [initial435WithFirstMiddleMask, if_pos firstNonprincipal]
  exact List.mem_filter.mpr ⟨mem_extendWithoutDownBeat_of_prefix len samePrefix legal nonprincipal, checks⟩

theorem filteredPrunedSupportReplay435_of_firstMiddleMasks {bankFor : Rows → RelabelBank}
    (checked : ∀ mask < 16, ∀ rows ∈ initial435WithFirstMiddleMask mask,
      filteredPrunedSupportLowerBlock 4 3 5 (bankFor rows) rows = true) :
    filteredPrunedSupportReplayBanks 4 3 5 bankFor = true :=
  filteredPrunedSupportReplayBanks_of_certifiedBlocks fun _ present =>
    let ⟨bound, sliced⟩ := mem_initial435WithFirstMiddleMask present
    checked _ bound _ sliced

#print axioms filteredPrunedSupportReplay435_of_firstMiddleMasks

end FiniteTopology.SortedLayerCatalogue

