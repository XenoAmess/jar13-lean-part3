module

public import FiniteTopologyR865DeepSix436SharedSupportPairLayout
public import FiniteTopologyR865DeepSixFourMiddleIncidenceBound
public import FiniteTopologyR865DeepSixFoldAntichainAndConnectedValue
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure
open scoped BigOperators

set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {P : Type*} [PartialOrder P] [Fintype P]

abbrev allMiddle (g : SharedPair436 P) (i : Fin 2 ⊕ Unit) := g.point (.inr (.inl i))
abbrev CommonLink (g : SharedPair436 P) := {q : P // g.low 0 < q}

def otherLow (i : Fin 2 ⊕ Unit) : Fin 4 :=
  match i with
  | .inl _ => 1
  | .inr _ => 2

theorem low_below_middle_iff (g : SharedPair436 P) (i : Fin 2 ⊕ Unit) (q : P) :
    q < g.allMiddle i ↔ q=g.low 0 ∨ q=g.low (otherLow i) := by
  rcases i with i | ⟨⟩
  · exact g.below_pair i q
  · exact g.below_third q

theorem all_middle_inj (g : SharedPair436 P) : Function.Injective g.allMiddle :=
  fun _ _ eq => Sum.inl.inj (Sum.inr.inj (g.point.injective eq))
theorem all_middle_ne_low (g : SharedPair436 P) (i : Fin 2 ⊕ Unit) (l : Fin 4) : g.allMiddle i ≠ g.low l :=
  fun eq => Sum.inr_ne_inl (g.point.injective eq)
theorem peak_ne_all_middle (g : SharedPair436 P) (a : Fin 6) (i : Fin 2 ⊕ Unit) : g.peak a ≠ g.allMiddle i :=
  fun eq => Sum.inr_ne_inl (Sum.inr.inj (g.point.injective eq))

theorem common_roles (g : SharedPair436 P) (q : P) :
    (∃ l, q=g.low l) ∨ (∃ i, q=g.allMiddle i) ∨ (∃ a, q=g.peak a) := by
  rcases g.roles q with lower | ⟨i,eq⟩ | eq | upper
  · exact Or.inl lower
  · exact Or.inr (Or.inl ⟨.inl i,eq⟩)
  · exact Or.inr (Or.inl ⟨.inr (),eq⟩)
  · exact Or.inr (Or.inr upper)

theorem common_below_middle (g : SharedPair436 P) (i : Fin 2 ⊕ Unit) : g.low 0 < g.allMiddle i :=
  (g.low_below_middle_iff i _).mpr (Or.inl rfl)

theorem common_link_roles (g : SharedPair436 P) (q : g.CommonLink) :
    (∃ i, q.val=g.allMiddle i) ∨ (∃ a, q.val=g.peak a) := by
  rcases g.common_roles q.val with ⟨l,eq⟩ | other
  · have lt : g.low 0 < g.low l := eq ▸ q.property
    exact (lt.not_ge (g.minimum l lt.le)).elim
  · exact other

theorem common_link_height (g : SharedPair436 P) {p q : g.CommonLink} (edge : p<q) :
    IsMin p ∧ ¬ IsMin q := by
  refine ⟨?_,fun min => edge.not_ge (min edge.le)⟩
  rcases g.common_link_roles p with ⟨i,eq⟩ | ⟨a,eq⟩
  · intro w below
    rcases lt_or_eq_of_le below with low | same
    · have actual : w.val < g.allMiddle i := eq ▸ low
      rcases (g.low_below_middle_iff i _).mp actual with isLow | isLow
      · exact (lt_irrefl _ (isLow ▸ w.property)).elim
      · have lt : g.low 0 < g.low (otherLow i) := isLow ▸ w.property
        exact (lt.not_ge (g.minimum (otherLow i) lt.le)).elim
    · exact same.ge
  · have maximal : IsMax p.val := eq.symm ▸ g.maximum a
    exact (edge.not_ge (maximal edge.le)).elim

theorem common_link_peaks_have_middle (g : SharedPair436 P)
    (link : ContractibleSpace (WithUpperSet g.CommonLink)) {a : Fin 6}
    (incident : g.low 0 < g.peak a) : ∃ i, g.allMiddle i < g.peak a := by
  by_contra! missing
  let p : g.CommonLink := ⟨g.peak a,incident⟩
  have isolated (q : g.CommonLink) (le : q≤p ∨ p≤q) : q=p := by
    apply Subtype.ext
    rcases le with before | after
    · rcases lt_or_eq_of_le before with lt | same
      · rcases g.common_link_roles q with ⟨i,eq⟩ | ⟨b,eq⟩
        · exact (missing i (eq ▸ lt)).elim
        · have max : IsMax q.val := eq.symm ▸ g.maximum b
          exact (lt.not_ge (max lt.le)).elim
      · exact congrArg Subtype.val same
    · exact (g.maximum a after).antisymm after
  let m : g.CommonLink := ⟨g.allMiddle (.inr ()),g.common_below_middle (.inr ())⟩
  exact g.peak_ne_all_middle a (.inr ()) (congrArg Subtype.val
    (eq_of_isolated_in_contractible_upper link p isolated m).symm)

theorem common_link_middle_unique (g : SharedPair436 P)
    (link : ContractibleSpace (WithUpperSet g.CommonLink)) {a b : Fin 6} (distinct : a≠b)
    {i j : Fin 2 ⊕ Unit} (ia : g.allMiddle i < g.peak a) (ib : g.allMiddle i < g.peak b)
    (ja : g.allMiddle j < g.peak a) (jb : g.allMiddle j < g.peak b) : i=j := by
  by_contra apart
  let x : g.CommonLink := ⟨g.allMiddle i,g.common_below_middle i⟩
  let y : g.CommonLink := ⟨g.allMiddle j,g.common_below_middle j⟩
  let p : g.CommonLink := ⟨g.peak a,(g.common_below_middle i).trans ia⟩
  let q : g.CommonLink := ⟨g.peak b,(g.common_below_middle i).trans ib⟩
  exact no_contractible_square_of_height_one (fun edge => g.common_link_height edge)
    (fun eq : x=y => apart (g.all_middle_inj (congrArg Subtype.val eq)))
    (fun eq : p=q => distinct (g.peak_inj (congrArg Subtype.val eq)))
    (show x<p from ia) (show x<q from ib) (show y<p from ja) (show y<q from jb) link

#print axioms common_link_peaks_have_middle
#print axioms common_link_middle_unique

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
