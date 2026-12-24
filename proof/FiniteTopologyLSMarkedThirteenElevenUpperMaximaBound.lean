module

public import FiniteTopologyLSMarkedThirteenElevenUpperTwoTopGeometry
import all FiniteTopologyLSDiscreteMaxima
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology Set ThirteenDualPath
open private principal_lower_categorical from FiniteTopologyLSDiscreteMaxima

theorem ordinary_at_most_maximal_count {P : Type*} [PartialOrder P] [Finite P] {a : Nat}
    (ordinary : HasOrdinaryCategory (WithLowerSet P) a) :
    a ≤ Nat.card {p : P // IsMax p} := by
  classical
  letI : Fintype {p : P // IsMax p} := Fintype.ofFinite _
  let labels : {p : P // IsMax p} ≃ Fin (Nat.card {p : P // IsMax p}) :=
    Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  have cover : HasCategoricalOpenCover (WithLowerSet P) (Nat.card {p : P // IsMax p}) := by
    refine ⟨fun i => Set.Iic (WithLowerSet.toLowerSet (labels.symm i).val),
      fun _ => principal_lower_categorical _,?_⟩
    intro x
    obtain ⟨peak,located,maximum⟩ :=
      (Set.toFinite (univ : Set P)).exists_le_maximal (mem_univ x.ofLowerSet)
    let beingMax : {p : P // IsMax p} := ⟨peak,fun p before => maximum.le_of_ge (mem_univ p) before⟩
    refine ⟨labels beingMax,?_⟩
    simp only [labels.symm_apply_apply]
    exact located
  exact Nat.le_of_not_gt (fun smaller => ordinary.2 _ smaller cover)

theorem deletion_maximal_count_le_of_nonmax {P : Type*} [PartialOrder P] [Finite P]
    {mark : P} (canAscend : ∃ peak, mark < peak) :
    Nat.card {x : {p : P // p ≠ mark} // IsMax x} ≤ Nat.card {x : P // IsMax x} := by
  obtain ⟨peak,above⟩ := canAscend
  let map : {x : {p : P // p ≠ mark} // IsMax x} → {x : P // IsMax x} :=
    fun x => ⟨x.val.val,fun y before => by
      by_cases eq : y = mark
      · have more : x.val.val < peak := lt_of_le_of_lt (eq ▸ before) above
        exact (not_le_of_gt more (x.property (show x.val ≤ ⟨peak,above.ne.symm⟩ from more.le))).elim
      · exact x.property (show x.val ≤ ⟨y,eq⟩ from before)⟩
  apply Nat.card_le_card_of_injective map
  intro x y same
  have visible := congrArg (fun p : {x : P // IsMax x} => p.val) same
  change x.val.val = y.val.val at visible
  exact Subtype.ext (Subtype.ext visible)

theorem actual_eleven_upper_at_most_nine_maxima
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    Nat.card {x : M.Point // IsMax x} ≤ 9 ∧
      Nat.card {x : {p : M.Point // p ≠ M.mark} // IsMax x} ≤ 9 := by
  let U := {x : M.Point // M.mark < x}
  obtain ⟨uSize,uConditions⟩ := actual_dual_eleven_upper_link_conditions M size actual irred empty one
  change Nat.card U = 11 at uSize
  obtain ⟨z,_,_,_,_,positions,above,aboveMark,aboveZ⟩ := actual_two_minimal_attachment M actual empty one
  let _ : Nontrivial Uᵒᵈ := Finite.one_lt_card_iff_nontrivial.mp (show 1 < Nat.card Uᵒᵈ by
    change 1 < Nat.card U
    omega)
  have bound := minimal_count_le_card_sub_two uConditions.contracts uConditions.noGreatest
  let map : {x : M.Point // IsMax x} → {x : Uᵒᵈ // IsMin x} := fun x => by
    have contained : M.mark < x.val := by
      rcases positions x.val with atMark | atOut | strict
      · have edge : x.val < above := atMark.symm ▸ aboveMark
        exact (not_le_of_gt edge (x.property edge.le)).elim
      · have edge : x.val < above := atOut.symm ▸ aboveZ
        exact (not_le_of_gt edge (x.property edge.le)).elim
      · exact strict
    let v : U := ⟨x.val,contained⟩
    have maximal : IsMax v := fun y lower => x.property lower
    exact ⟨OrderDual.toDual v,isMin_toDual_iff.mpr maximal⟩
  have injective : Function.Injective map := by
    intro x y same
    have visible := congrArg (fun t : {x : Uᵒᵈ // IsMin x} => (OrderDual.ofDual t.val).val) same
    change x.val = y.val at visible
    exact Subtype.ext visible
  have oldBound := (Nat.card_le_card_of_injective map injective).trans bound
  have nines : Nat.card {x : M.Point // IsMax x} ≤ 9 := by
    change Nat.card {x : M.Point // IsMax x} ≤ Nat.card U - 2 at oldBound
    omega
  exact ⟨nines,(deletion_maximal_count_le_of_nonmax ⟨above,aboveMark⟩).trans nines⟩

theorem actual_eleven_upper_ordinary_at_most_nine
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    a ≤ 9 ∧ b ≤ 9 := by
  obtain ⟨_,_,_,before,after⟩ := actual_endpoints M actual
  obtain ⟨source,target⟩ := actual_eleven_upper_at_most_nine_maxima M size actual irred empty one
  exact ⟨(ordinary_at_most_maximal_count before.1).trans source,
    (ordinary_at_most_maximal_count after.1).trans target⟩

#print axioms ordinary_at_most_maximal_count
#print axioms actual_eleven_upper_at_most_nine_maxima
#print axioms actual_eleven_upper_ordinary_at_most_nine

end FiniteTopology.MarkedOrder.ThirteenOneSide
