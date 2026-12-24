module

public import FiniteTopologyLSMarkedThirteenOneSideSizeTable
public import FiniteTopologyLSMarkedSingleOutsiderMaxima
public import FiniteTopologyLSMarkedSingleOutsiderBeatConstraints
public import FiniteTopologyTopologicalEncoding
public import FiniteTopologyModernMarkedCatalogue
import all FiniteTopologyLSMarkedThirteenModernContractibleLinks
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath ThirteenDualOneOutsider
open private card_splitMark from FiniteTopologyLSMarkedThirteenModernContractibleLinks

theorem actual_two_minimal_attachment
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ z : M.Point, IsMin M.mark ∧ IsMin z ∧ ¬ z ≤ M.mark ∧ ¬ M.mark ≤ z ∧
      (∀ x : M.Point, x = M.mark ∨ x = z ∨ M.mark < x) ∧
      ∃ y : M.Point, M.mark < y ∧ z < y := by
  obtain ⟨out,only⟩ := Nat.card_eq_one_iff_exists.mp one
  let z := out.val
  have unique (x : M.Point) (low : ¬ x ≤ M.mark) (high : ¬ M.mark ≤ x) : x = z :=
    congrArg Subtype.val (only ⟨x,low,high⟩)
  have minMark : IsMin M.mark := by
    intro x below
    by_contra notAbove
    have positive : 0 < Nat.card {q : M.Point // q < M.mark} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨x,lt_of_le_not_ge below notAbove⟩⟩,inferInstance⟩
    omega
  have minZ : IsMin z := by
    intro x below
    have notAbove : ¬ M.mark ≤ x := fun h => out.property.2 (h.trans below)
    have notBelow : ¬ x ≤ M.mark := fun h => notAbove (minMark h)
    exact le_of_eq (unique x notBelow notAbove).symm
  refine ⟨z,minMark,minZ,out.property.1,out.property.2,?_ ,?_⟩
  · intro x
    by_cases below : x ≤ M.mark
    · exact Or.inl (le_antisymm below (minMark below))
    by_cases above : M.mark ≤ x
    · exact Or.inr (Or.inr (lt_of_le_not_ge above below))
    · exact Or.inr (Or.inl (unique x below above))
  · obtain ⟨y,above,beyond⟩ := singleton_outsider_has_upper_successor M actual z out.property unique
    refine ⟨y,above,lt_of_le_of_ne beyond ?_⟩
    intro same
    apply out.property.2
    change M.mark ≤ z
    rw [same]
    exact above.le

/-- Every actual upper-oriented eleven-zero type is obtained by adding two incomparable
minima to an eleven-point strict upper order. The outsider is specified by an ideal
of the dual upper order. -/
theorem actual_eleven_upper_link_attachment
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ r : Rows, ∃ R : StrictOrder 11 r,
      (∀ x : CategoryOrder R, ¬ DownBeat x) ∧
      (∀ x : CategoryOrder R, ¬ ∀ y : CategoryOrder R, y ≤ x) ∧
      ContractibleSpace (WithUpperSet (CategoryOrder R)) ∧
      3 ≤ Nat.card {x : CategoryOrder R // IsMin x} ∧
      ∃ up ∈ ideals 11 r, ∃ encoded : StrictOrder 13 (rows 0 11 [] r 0 up),
        MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M := by
  classical
  let U := {x : M.Point // M.mark < x}
  have total := card_splitMark (x := M.mark)
  have eleven : Nat.card U = 11 := by
    change Nat.card {x : M.Point // M.mark < x} = 11
    omega
  obtain ⟨_,_,nonBeat,_,_⟩ := actual_endpoints M actual
  obtain ⟨_,_,direction⟩ := single_link_size_constraints M size actual irred
  have upperContract : ContractibleSpace (WithUpperSet U) := by
    rcases direction with ⟨small,_,_,_⟩ | ⟨_,_,_,contract⟩
    · omega
    · exact contract
  obtain ⟨bottom,bottomOrder,bottomLength,⟨low⟩⟩ :=
    exists_strictOrder_rows {x : M.Point // x < M.mark} empty
  have bottomNull := List.length_eq_zero_iff.mp bottomLength
  subst bottom
  obtain ⟨r,R,_,⟨upper⟩⟩ := exists_strictOrder_rows Uᵒᵈ (n := 11) eleven
  let highFrom : Uᵒᵈ ≃o CategoryOrder R := upper
  let high : CategoryOrder R ≃o Uᵒᵈ := highFrom.symm
  let fromUpper : CategoryOrder R ≃ U := high.toEquiv.trans OrderDual.ofDual
  have noDown (u : CategoryOrder R) : ¬ DownBeat u := by
    rintro ⟨v,before,greatest⟩
    let x := fromUpper u
    let y := fromUpper v
    have step : x.val < y.val := high.strictMono before
    apply (noSameColorBeat_mark_iff M.mark).mp irred x.val y.val x.property.ne.symm y.property.ne.symm
    refine Or.inl ⟨step,fun z beyond => ?_⟩
    let w : Uᵒᵈ := OrderDual.toDual ⟨z,x.property.trans beyond⟩
    have earlier : w < high u := beyond
    have original : high.symm w < u := by
      apply high.lt_iff_lt.mp
      rw [high.apply_symm_apply]
      exact earlier
    change w ≤ high v
    rw [←high.apply_symm_apply w]
    exact high.monotone (greatest (high.symm w) original)
  have noGreatest (u : CategoryOrder R) : ¬ ∀ v : CategoryOrder R, v ≤ u := by
    intro above
    apply (not_or.mp nonBeat).1
    let y := fromUpper u
    refine ⟨y.val,y.property,fun z beyond => ?_⟩
    let w : Uᵒᵈ := OrderDual.toDual ⟨z,beyond⟩
    change w ≤ high u
    rw [←high.apply_symm_apply w]
    exact high.monotone (above (high.symm w))
  have converted : ContractibleSpace (WithUpperSet (CategoryOrder R)) :=
    (upperSetHomeomorph high).contractibleSpace_iff.mpr
      ((WithUpperSet.toDualHomeomorph (α := Uᵒᵈ)).contractibleSpace_iff.mpr
        ((contractible_upperSet_iff_lowerSet U).mp upperContract))
  have minMax (x : CategoryOrder R) : IsMin x ↔ IsMax (fromUpper x) :=
    high.isMin_apply.symm.trans (isMin_toDual_iff (a := fromUpper x))
  let extrema := Equiv.subtypeEquiv (p := fun x : CategoryOrder R => IsMin x)
    (q := fun x : U => IsMax x) fromUpper minMax
  have minCount : 3 ≤ Nat.card {x : CategoryOrder R // IsMin x} :=
    (actual_single_outsider_upper_maxima_at_least_three M actual one).trans_eq
      (Nat.card_congr extrema).symm
  let lowFrom : {x : M.Point // x < M.mark} ≃o CategoryOrder bottomOrder := low
  obtain ⟨atOut⟩ := oneOutsider one
  obtain ⟨down,downIdeal,up,upIdeal,encoded,labels,pin⟩ :=
    covers_actual lowFrom.symm high atOut size
  have zero : down = 0 := by
    have small := (mem_ideals_iff down).mp downIdeal
    omega
  subst down
  exact ⟨r,R,noDown,noGreatest,converted,minCount,up,upIdeal,encoded,⟨labels,pin⟩⟩

#print axioms actual_two_minimal_attachment
#print axioms actual_eleven_upper_link_attachment

end FiniteTopology.MarkedOrder.ThirteenOneSide