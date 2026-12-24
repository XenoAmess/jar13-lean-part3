module

public import FiniteTopologyR865OriginalOneBeatOneMiddleFloor
public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure
open R865DeepSixThreshold.RepeatedMiddle (upBeat_of_contractible_antichain_link)

/-- A genuine two-chart marked deletion cannot mark a maximal element of a
weak-point-free two-step ordinary core. -/
theorem not_maximal_mark_in_two_insertions_of_noWeak_core
    {P : Type} [PartialOrder P] [Fintype P] {x u v : P}
    (xu : x ≠ u) (xv : x ≠ v) (clean : NoWeakPoint {y : P // y ≠ u ∧ y ≠ v})
    (point : IsWeakPoint x) (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2) :
    ¬ IsMax (⟨x,⟨xu,xv⟩⟩ : {y : P // y ≠ u ∧ y ≠ v}) := by
  classical
  intro maximal
  let C := {y : P // y ≠ u ∧ y ≠ v}
  let mark : C := ⟨x,⟨xu,xv⟩⟩
  have possible {y : P} (xy : x < y) : y = u ∨ y = v := by
    by_contra! none
    exact maximal.not_lt (show mark < (⟨y,none⟩ : C) from xy)
  have both : x < u ∧ x < v := by
    by_cases aboveU : x < u
    · by_cases aboveV : x < v
      · exact ⟨aboveU,aboveV⟩
      · exact (notBeat (Or.inl ⟨u,aboveU,fun _ xy =>
          ((possible xy).resolve_right (fun eq => aboveV (eq ▸ xy))).ge⟩)).elim
    · by_cases aboveV : x < v
      · exact (notBeat (Or.inl ⟨v,aboveV,fun _ xy =>
          ((possible xy).resolve_left (fun eq => aboveU (eq ▸ xy))).ge⟩)).elim
      · have maxP : IsMax x := by
          intro y xy
          rcases lt_or_eq_of_le xy with strict | same
          · exact ((possible strict).elim (fun eq => aboveU (eq ▸ strict))
              (fun eq => aboveV (eq ▸ strict))).elim
          · exact same.ge
        have low := ordinary_le_succ_of_maximal_deletion maxP before after
        omega
  rcases point with lower | upper
  · let e : {y : P // y < x} ≃o {y : C // y < mark} :=
      ⟨⟨fun y => ⟨⟨y.val,⟨fun eq => (eq ▸ y.property).not_gt both.1,
          fun eq => (eq ▸ y.property).not_gt both.2⟩⟩,y.property⟩,
        fun y => ⟨y.val.val,y.property⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
    exact clean mark (Or.inl ((upperSetHomeomorph e).contractibleSpace_iff.mp lower))
  · have uv : ¬ u ≤ v := by
      intro uv
      exact notBeat (Or.inl ⟨u,both.1,fun _ xy =>
        (possible xy).elim (fun eq => eq.ge) (fun eq => eq.symm ▸ uv)⟩)
    have vu : ¬ v ≤ u := by
      intro vu
      exact notBeat (Or.inl ⟨v,both.2,fun _ xy =>
        (possible xy).elim (fun eq => eq.symm ▸ vu) (fun eq => eq.ge)⟩)
    have anti (y z : {y : P // x < y}) (le : y ≤ z) : y = z := by
      rcases possible y.property with yu | yv <;> rcases possible z.property with zu | zv
      · exact Subtype.ext (yu.trans zu.symm)
      · exact (uv (yu ▸ zv ▸ (show y.val ≤ z.val from le))).elim
      · exact (vu (yv ▸ zu ▸ (show y.val ≤ z.val from le))).elim
      · exact Subtype.ext (yv.trans zv.symm)
    exact notBeat (Or.inl (upBeat_of_contractible_antichain_link x anti upper))

#print axioms not_maximal_mark_in_two_insertions_of_noWeak_core

end FiniteTopology.WeakTwoThirteenSevenTwoModern
