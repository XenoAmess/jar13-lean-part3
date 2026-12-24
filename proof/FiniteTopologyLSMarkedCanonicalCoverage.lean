module

public import FiniteTopologyLSMarkedPaddingProfileSound
public import FiniteTopologyLSMarkedCanonicalRows
public import FiniteTopologyBeatDescriptorEnumeration

@[expose] public section


namespace FiniteTopology.MarkedOrder

private def encodeRows {P : Type} [PartialOrder P] [DecidableLT P] {n : Nat}
    (label : P ≃ Fin n) : Rows :=
  List.ofFn fun i : Fin n =>
    extensionMask (fun j => if bounded : j < n then
      decide (label.symm i < label.symm ⟨j,bounded⟩) else false) n

private theorem strict_encodeRows {P : Type} [PartialOrder P] [DecidableLT P] {n : Nat}
    (label : P ≃ Fin n) (i j : Fin n) :
    strict (encodeRows label) i j = true ↔ label.symm i < label.symm j := by
  simp [strict,encodeRows,List.getElem?_eq_getElem,List.getElem_ofFn,
    testBit_extensionMask,i.isLt,j.isLt]

private theorem strictOrder_encodeRows {P : Type} [PartialOrder P] [DecidableLT P] {n : Nat}
    (label : P ≃ Fin n) : StrictOrder n (encodeRows label) := by
  refine ⟨fun i => ?_,fun i j k first second => ?_⟩
  · apply Bool.eq_false_iff.mpr
    exact fun tested => (lt_irrefl _) ((strict_encodeRows label i i).mp tested)
  · exact (strict_encodeRows label i k).mpr
      (((strict_encodeRows label i j).mp first).trans ((strict_encodeRows label j k).mp second))

private def orderIso_of_encodeRows {P : Type} [PartialOrder P] [DecidableLT P] {n : Nat}
    (label : P ≃ Fin n) : CategoryOrder (strictOrder_encodeRows label) ≃o P := by
  refine ⟨label.symm,?_⟩
  intro i j
  let i₀ : Fin n := i
  let j₀ : Fin n := j
  change label.symm i₀ ≤ label.symm j₀ ↔ (i₀ = j₀ ∨ strict (encodeRows label) i₀ j₀ = true)
  rw [le_iff_eq_or_lt, label.symm.apply_eq_iff_eq, strict_encodeRows]

private theorem strictOrder_of_relabelledRows {n : Nat} {row : Rows}
    (order : StrictOrder n row) (perm : Equiv.Perm (Fin n)) :
    StrictOrder n (relabelledRows row perm) := by
  refine ⟨fun i => ?_,fun i j k first second => ?_⟩
  · rw [strict_relabelledRows]
    exact order.irrefl (perm.symm i)
  · rw [strict_relabelledRows] at first second ⊢
    exact order.trans (perm.symm i) (perm.symm j) (perm.symm k) first second

private def orderIso_of_relabelledRows {n : Nat} {row : Rows} (order : StrictOrder n row)
    (perm : Equiv.Perm (Fin n)) :
    CategoryOrder (strictOrder_of_relabelledRows order perm) ≃o CategoryOrder order := by
  refine ⟨perm.symm,?_⟩
  intro i j
  let i₀ : Fin n := i
  let j₀ : Fin n := j
  change (perm.symm i₀ = perm.symm j₀ ∨ strict row (perm.symm i₀) (perm.symm j₀) = true) ↔
    (i₀ = j₀ ∨ strict (relabelledRows row perm) i₀ j₀ = true)
  rw [perm.symm.apply_eq_iff_eq,strict_relabelledRows]

/-- Every finite marked order has a representative given by its minimum
row list with the marked label kept at the final index. -/
theorem exists_canonical_marked_rows (M : MarkedOrder.{0}) [Finite M.Point]
    {n : Nat} (size : Nat.card M.Point = n+1) :
    ∃ row, ∃ order : StrictOrder (n+1) row,
      markedCanonicalRows row (Fin.last n) (Fin.last n) = row ∧
      ∃ iso : CategoryOrder order ≃o M.Point, iso (Fin.last n) = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  have count : Fintype.card M.Point = n+1 := Nat.card_eq_fintype_card.symm.trans size
  let label := (Fintype.equivFin M.Point).trans (finCongr count)
  let initial := encodeRows label
  let marker := label M.mark
  let normal := markedCanonicalRows initial marker (Fin.last n)
  obtain ⟨perm,filtered,image⟩ := Finset.mem_image.mp (markedCanonicalRows_mem initial marker (Fin.last n))
  have atEnd : perm marker = Fin.last n := (Finset.mem_filter.mp filtered).2
  let typed := strictOrder_encodeRows label
  let order := strictOrder_of_relabelledRows typed perm
  let relabelled := orderIso_of_relabelledRows typed perm
  have sends : relabelled (Fin.last n) = marker := by
    change perm.symm (Fin.last n) = marker
    rw [← atEnd,Equiv.symm_apply_apply]
  have idempotent :
      markedCanonicalRows (relabelledRows initial perm) (Fin.last n) (Fin.last n) = normal :=
    (markedCanonicalRows_eq_iff order typed (Fin.last n) marker (Fin.last n)).mpr
      ⟨relabelled,sends⟩
  have canonical : markedCanonicalRows (relabelledRows initial perm) (Fin.last n) (Fin.last n) =
      relabelledRows initial perm := idempotent.trans image.symm
  refine ⟨_,order,canonical,relabelled.trans (orderIso_of_encodeRows label),?_⟩
  change label.symm (relabelled (Fin.last n)) = M.mark
  rw [sends,show marker = label M.mark from rfl,Equiv.symm_apply_apply]

#print axioms exists_canonical_marked_rows

end FiniteTopology.MarkedOrder