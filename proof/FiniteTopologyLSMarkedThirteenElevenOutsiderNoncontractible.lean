module

public import FiniteTopologyRealizationWeakInsertion
public import FiniteTopologyLSMarkedThirteenElevenUpperLinkFilter
import all FiniteTopologyWeakPointSpace
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology

open Topology
open private contractible_of_extreme from FiniteTopologyWeakPointSpace

/-- A weak point with a contractible realized deletion can be restored without
changing contractibility of the order realization. -/
theorem orderRealization_reattach_weak_point {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (p : P) (weak : IsWeakPoint p) [Fintype {x : P // x ≠ p}]
    (deleted : ContractibleSpace (OrderRealization {x : P // x ≠ p})) :
    ContractibleSpace (OrderRealization P) := by
  classical
  letI : Fintype (ComparableLink p) := Fintype.ofFinite _
  letI : ContractibleSpace (WithUpperSet (ComparableLink p)) :=
    comparableLink_contractible_of_weakPoint p weak
  have topLink : ContractibleSpace (OrderRealization (ComparableLink p)) :=
    orderRealization_contractible_of_weakly_contractible inferInstance
      fun n x => homotopyGroup_subsingleton_of_contractible (Fin n) _ x
  letI : ContractibleSpace (Realization (vertexLink (chainFaces P) p)) :=
    (orderRealizationVertexLink p).contractibleSpace_iff.mp topLink
  letI : ContractibleSpace (Realization (vertexDeletion (chainFaces P) p)) :=
    (orderRealizationVertexDeletion p).contractibleSpace_iff.mp deleted
  exact realization_reattach_contractible_vertex (K := chainFaces P)
    (fun _ _ subset chain => chain.mono fun _ selected => subset selected) p

theorem orderRealization_contractible_iff_remove_weak_point {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] (p : P) (weak : IsWeakPoint p)
    [Fintype {x : P // x ≠ p}] :
    ContractibleSpace (OrderRealization P) ↔ ContractibleSpace (OrderRealization {x : P // x ≠ p}) := by
  constructor
  · intro source
    have contracted := weaklyContractible_of_orderRealization_contractible source
    have survivor := weaklyContractible_delete_weakPoint contracted p weak
    exact orderRealization_contractible_of_weakly_contractible survivor.1 survivor.2
  · exact orderRealization_reattach_weak_point p weak

#print axioms orderRealization_reattach_weak_point
#print axioms orderRealization_contractible_iff_remove_weak_point

namespace MarkedOrder.ThirteenOneSide

open ThirteenDualOneOutsider

/-- In the actual weak-two atlas, an outsider whose deletion exposes a minimum
cannot have a contractible strict upper or lower neighbourhood. -/
theorem actual_not_weak_of_least_after_erase
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat} (actual : HasAtlasProfile M a i b j)
    (z : M.Point) (least : ∃ low : {x : M.Point // x ≠ z}, ∀ q, low ≤ q) :
    ¬ IsWeakPoint z := by
  classical
  let _ : Fintype M.Point := Fintype.ofFinite _
  let _ : Fintype {x : M.Point // x ≠ z} := Fintype.ofFinite _
  intro weak
  obtain ⟨low,minimum⟩ := least
  letI : ContractibleSpace (WithUpperSet {x : M.Point // x ≠ z}) :=
    contractible_of_extreme low (Or.inl minimum)
  have deleted : ContractibleSpace (OrderRealization {x : M.Point // x ≠ z}) :=
    orderRealization_contractible_of_weakly_contractible inferInstance
      fun n q => homotopyGroup_subsingleton_of_contractible (Fin n) _ q
  have source := orderRealization_reattach_weak_point z weak deleted
  obtain ⟨_,_,_,profile⟩ := actual
  have categoryTwo := profile.holds.2.1.2.1
  exact categoryTwo.2 1 (by decide) (ordinary_category_one_of_contractible source).1

theorem actual_two_minimal_attachment_outsider_not_weak
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat} (actual : HasAtlasProfile M a i b j)
    (z : M.Point) (out : ¬ M.mark ≤ z)
    (positions : ∀ x : M.Point, x = M.mark ∨ x = z ∨ M.mark < x) :
    ¬ IsWeakPoint z := by
  let m : {x : M.Point // x ≠ z} := ⟨M.mark,fun eq => out (le_of_eq eq)⟩
  apply actual_not_weak_of_least_after_erase M actual z
  refine ⟨m,fun q => ?_⟩
  rcases positions q with eq | exclude | lt
  · exact le_of_eq (Subtype.ext eq.symm)
  · exact (q.property exclude).elim
  · exact lt.le

theorem actual_eleven_upper_attachment_has_noncontractible_outsider
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat} (actual : HasAtlasProfile M a i b j)
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ z : M.Point, IsMin z ∧ ¬ z ≤ M.mark ∧ ¬ M.mark ≤ z ∧
      ¬ ContractibleSpace (WithUpperSet {x : M.Point // z < x}) := by
  obtain ⟨z,_,minZ,notLower,notUpper,positions,_⟩ := actual_two_minimal_attachment M actual empty one
  exact ⟨z,minZ,notLower,notUpper,fun upper =>
    actual_two_minimal_attachment_outsider_not_weak M actual z notUpper positions (Or.inr upper)⟩

#print axioms actual_not_weak_of_least_after_erase
#print axioms actual_two_minimal_attachment_outsider_not_weak
#print axioms actual_eleven_upper_attachment_has_noncontractible_outsider


/-- Row reflection of the additional outsider filter used in the eleven-point
upper-link enumeration. -/
theorem eleven_upper_outsider_check_of_actual {r : Rows} {up : Nat}
    (order : StrictOrder 13 (rows 0 11 [] r 0 up)) {a i b j : Nat}
    (actual : HasAtlasProfile (ofRows order (ThirteenDualOneOutsider.mark 0 11)) a i b j) :
    weakWithin (rows 0 11 [] r 0 up) (List.range 13)
      (ThirteenDualOneOutsider.place 0 11 (.inr 0)).val = false := by
  let M := ofRows order (ThirteenDualOneOutsider.mark 0 11)
  let _ : Finite M.Point := by change Finite (Fin 13); infer_instance
  let z : M.Point := ThirteenDualOneOutsider.place 0 11 (.inr 0)
  have distinct : M.mark ≠ z := by
    intro eq
    have impossible := (ThirteenDualOneOutsider.place 0 11).injective eq
    contradiction
  have noLE : ¬ M.mark ≤ z := by
    intro le
    rcases le_iff_eq_or_lt.mp le with eq | edge
    · exact distinct eq
    change strict (rows 0 11 [] r 0 up)
      (ThirteenDualOneOutsider.mark 0 11) (ThirteenDualOneOutsider.place 0 11 (.inr 0)) = true at edge
    rw [ThirteenDualOneOutsider.strict_rows] at edge
    simp [ThirteenDualOneOutsider.mark,ThirteenDualOneOutsider.relation] at edge
  have positions (x : M.Point) : x = M.mark ∨ x = z ∨ M.mark < x := by
    let p := ThirteenDualOneOutsider.place 0 11
    let label : Fin 13 := x
    have recovered : p (p.symm label) = label := p.apply_symm_apply label
    rcases tag : p.symm label with (((i | i) | i) | i)
    · exact Fin.elim0 i
    · have only : i = 0 := Subsingleton.elim _ _
      simp only [tag,only] at recovered
      exact Or.inl recovered.symm
    · refine Or.inr (Or.inr ?_)
      change strict (rows 0 11 [] r 0 up) (ThirteenDualOneOutsider.mark 0 11) label = true
      rw [ThirteenDualOneOutsider.strict_rows]
      simp only [tag,ThirteenDualOneOutsider.mark,Equiv.symm_apply_apply,ThirteenDualOneOutsider.relation,p]
    · have only : i = 0 := Subsingleton.elim _ _
      simp only [tag,only] at recovered
      exact Or.inr (Or.inl recovered.symm)
  apply Bool.eq_false_iff.mpr
  intro check
  exact actual_two_minimal_attachment_outsider_not_weak M actual z noLE positions
    ((weakWithin_iff_isWeakPoint order (show Fin 13 from z)).mp check)

/-- The actual upper eleven-point geometry supplies both the complete strict-link
conditions and the finite non-weakness test for the outsider. -/
theorem actual_eleven_upper_mask_geometry_with_outsider_test
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ r : Rows, ∃ R : StrictOrder 11 r,
      ElevenUpperLinkConditions (CategoryOrder R) ∧
      ∃ up ∈ ideals 11 r,
        (∀ u v : CategoryOrder R, u < v → (∀ x : CategoryOrder R, u < x → v ≤ x) →
          up.testBit (show Fin 11 from u).val = true ∧
          up.testBit (show Fin 11 from v).val = false) ∧
        ∃ encoded : StrictOrder 13 (rows 0 11 [] r 0 up),
          weakWithin (rows 0 11 [] r 0 up) (List.range 13)
            (ThirteenDualOneOutsider.place 0 11 (.inr 0)).val = false ∧
          MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M := by
  obtain ⟨r,R,noDown,noGreatest,contracts,minima,up,legal,blocks,encoded,related⟩ :=
    actual_eleven_upper_link_mask_geometry M size actual irred empty one
  obtain ⟨e,mark⟩ := related.symm
  let _ : Finite (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)).Point := by
    change Finite (Fin 13)
    infer_instance
  have rosterActual := actual.of_orderIso e mark
  exact ⟨r,R,⟨noDown,noGreatest,contracts,minima⟩,
    up,legal,blocks,encoded,eleven_upper_outsider_check_of_actual encoded rosterActual,related⟩

#print axioms eleven_upper_outsider_check_of_actual
#print axioms actual_eleven_upper_mask_geometry_with_outsider_test

end MarkedOrder.ThirteenOneSide

end FiniteTopology
