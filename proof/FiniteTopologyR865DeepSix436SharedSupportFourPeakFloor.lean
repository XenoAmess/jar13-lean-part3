module

public import FiniteTopologyR865DeepSix436SharedSupportSourcePeakPair
public import FiniteTopologyR865DeepSixOneMiddleSquareCategoricalObstruction
public import FiniteTopologyR865DeepSixCommonLowerCornerRetraction

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure

variable {P : Type*} [PartialOrder P] [Fintype P]

abbrev MarkDeleted (g : SharedPair436 P) := {p : P // p ≠ g.low 1}
abbrev Folded (g : SharedPair436 P) := {p : g.MarkDeleted // ¬ ∃ i : Fin 2, p.val = g.foot i}

def retainedLow (g : SharedPair436 P) {a : Fin 4} (survives : a≠1) : g.Folded :=
  ⟨⟨g.low a,fun eq => survives (g.low_inj eq)⟩,fun ⟨i,eq⟩ => g.foot_ne_low i a eq.symm⟩

def retainedPeak (g : SharedPair436 P) (i : Fin 6) : g.Folded :=
  ⟨⟨g.peak i,g.peak_ne_low i 1⟩,fun ⟨j,eq⟩ => g.peak_ne_foot i j eq⟩

def retainedThird (g : SharedPair436 P) : g.Folded :=
  ⟨⟨g.third,g.third_ne_low 1⟩,fun ⟨i,eq⟩ =>
    Sum.inr_ne_inl (Sum.inl.inj (Sum.inr.inj (g.point.injective eq)))⟩

theorem fold_mark_deleted_support_pair (g : SharedPair436 P) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet g.MarkDeleted) b) :
    HasCategoricalOpenCover (WithLowerSet g.Folded) b := by
  classical
  let c := g.retainedLow (show (0:Fin 4)≠1 from by decide)
  apply cover_of_folding_common_lower_corner
    (fun p : g.MarkDeleted => ∃ j : Fin 2, p.val=g.foot j)
    c.val c.property ?_ ?_ cover
  · intro y
    rintro ⟨j,eq⟩
    change g.low 0 ≤ y.val
    exact eq.symm ▸ ((g.below_pair j _).mpr (Or.inl rfl)).le
  · intro x y notRemoved
    rintro ⟨j,eq⟩ le
    change x.val ≤ g.low 0
    have haveLe : x.val ≤ g.foot j := eq ▸ le
    have strict := lt_of_le_of_ne haveLe (fun same => notRemoved ⟨j,same⟩)
    rcases (g.below_pair j _).mp strict with zero | removed
    · exact zero.le
    · exact (x.property removed).elim

theorem folded_roles (g : SharedPair436 P) (p : g.Folded) :
    IsMin p ∨ p=g.retainedThird ∨ IsMax p := by
  rcases g.roles p.val.val with ⟨a,eq⟩ | ⟨i,eq⟩ | eq | ⟨a,eq⟩
  · apply Or.inl
    intro q le
    have small : IsMin p.val.val := eq.symm ▸ g.minimum a
    exact small le
  · exact (p.property ⟨i,eq⟩).elim
  · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext eq)))
  · apply Or.inr
    apply Or.inr
    intro q le
    have large : IsMax p.val.val := eq.symm ▸ g.maximum a
    exact large le

theorem retainedLow_isMin (g : SharedPair436 P) {i : Fin 4} (keep : i≠1) :
    IsMin (g.retainedLow keep) := fun _ h => g.minimum i h

theorem retainedPeak_isMax (g : SharedPair436 P) (i : Fin 6) :
    IsMax (g.retainedPeak i) := fun _ h => g.maximum i h

theorem retainedThird_notMin (g : SharedPair436 P) : ¬ IsMin g.retainedThird := by
  have below := (g.below_third (g.low 0)).mpr (Or.inl rfl)
  let zero := g.retainedLow (show (0:Fin 4)≠1 from by decide)
  have strict : zero < g.retainedThird := below
  exact fun minimal => strict.not_ge (minimal strict.le)

theorem retainedThird_notMax (g : SharedPair436 P) : ¬ IsMax g.retainedThird := by
  intro maximal
  obtain ⟨q,after⟩ := not_isMax_iff.mp g.third_not_max
  rcases g.roles q with ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩
  · exact after.not_ge (g.minimum i after.le)
  · rcases (g.below_pair i _).mp after with h | h
    · exact g.third_ne_low 0 h
    · exact g.third_ne_low 1 h
  · exact (lt_irrefl _) after
  · have strict : g.retainedThird < g.retainedPeak i := after
    exact strict.not_ge (maximal strict.le)

theorem different_low_retained (g : SharedPair436 P) {i j : Fin 4} {ki : i≠1} {kj : j≠1}
    (apart : i≠j) : g.retainedLow ki ≠ g.retainedLow kj := by
  intro eq
  exact apart (g.low_inj (congrArg (fun p : g.Folded => p.val.val) eq))

theorem different_peak_retained (g : SharedPair436 P) {i j : Fin 6} (apart : i≠j) :
    g.retainedPeak i ≠ g.retainedPeak j := by
  intro eq
  exact apart (g.peak_inj (congrArg (fun p : g.Folded => p.val.val) eq))

theorem no_folded_categorical_open_with_same_foot_peaks (g : SharedPair436 P)
    (link : ContractibleSpace (WithUpperSet g.Link))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (i : Fin 2) {a b : Fin 6} (apart : a≠b)
    (toA : g.foot i < g.peak a) (toB : g.foot i < g.peak b)
    {U : Set (WithLowerSet g.Folded)}
    (inA : WithLowerSet.toLowerSet (g.retainedPeak a) ∈ U)
    (inB : WithLowerSet.toLowerSet (g.retainedPeak b) ∈ U) :
    ¬ IsCategoricalOpen U := by
  let zero := g.retainedLow (show (0:Fin 4)≠1 from by decide)
  have underA : zero < g.retainedPeak a := ((g.below_pair i _).mpr (Or.inl rfl)).trans toA
  have underB : zero < g.retainedPeak b := ((g.below_pair i _).mpr (Or.inl rfl)).trans toB
  have pNe := g.different_peak_retained apart
  by_cases fourth : g.low 3 ≤ g.peak a ∧ g.low 3 ≤ g.peak b
  · let extra := g.retainedLow (show (3:Fin 4)≠1 from by decide)
    have extraA : extra < g.retainedPeak a := (show g.low 3 < g.peak a from lt_of_le_of_ne fourth.1 (g.peak_ne_low a 3).symm)
    have extraB : extra < g.retainedPeak b := (show g.low 3 < g.peak b from lt_of_le_of_ne fourth.2 (g.peak_ne_low b 3).symm)
    have split : extra < g.retainedThird → ¬ (g.retainedThird < g.retainedPeak a ∧
        g.retainedThird < g.retainedPeak b) := by
      intro impossible
      have strict : g.low 3 < g.third := impossible
      rcases (g.below_third _).mp strict with eq | eq
      · exact ((by decide : (3:Fin 4)≠0) (g.low_inj eq)).elim
      · exact ((by decide : (3:Fin 4)≠2) (g.low_inj eq)).elim
    exact no_categorical_pair_with_one_middle g.folded_roles
      (g.retainedLow_isMin _) (g.retainedLow_isMin _) (g.retainedPeak_isMax a) (g.retainedPeak_isMax b)
      g.retainedThird_notMin g.retainedThird_notMax
      (g.different_low_retained (by decide : (0:Fin 4)≠3)) pNe underA underB extraA extraB split inA inB
  · obtain ⟨two,noBoth⟩ :=
      g.same_foot_peak_pair_without_fourth_minimum link peaks before i apart toA toB fourth
    let extra := g.retainedLow (show (2:Fin 4)≠1 from by decide)
    have extraA : extra < g.retainedPeak a := (show g.low 2 < g.peak a from lt_of_le_of_ne two.1 (g.peak_ne_low a 2).symm)
    have extraB : extra < g.retainedPeak b := (show g.low 2 < g.peak b from lt_of_le_of_ne two.2 (g.peak_ne_low b 2).symm)
    have split : extra < g.retainedThird → ¬ (g.retainedThird < g.retainedPeak a ∧
        g.retainedThird < g.retainedPeak b) := by
      rintro _ ⟨first,second⟩
      exact noBoth ⟨first.le,second.le⟩
    exact no_categorical_pair_with_one_middle g.folded_roles
      (g.retainedLow_isMin _) (g.retainedLow_isMin _) (g.retainedPeak_isMax a) (g.retainedPeak_isMax b)
      g.retainedThird_notMin g.retainedThird_notMax
      (g.different_low_retained (by decide : (0:Fin 4)≠2)) pNe underA underB extraA extraB split inA inB

/-- This condition skips the expensive target analysis when the marked side
with the two repeated lower supports has a foot incident with four peaks. -/
theorem floor_of_repeated_support_foot_with_four_peaks (g : SharedPair436 P)
    (link : ContractibleSpace (WithUpperSet g.Link))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (i : Fin 2) (labels : Fin 4 ↪ Fin 6)
    (edges : ∀ j : Fin 4, g.foot i < g.peak (labels j)) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet g.MarkDeleted) b) : 4 ≤ b := by
  apply four_points_categorically_separated_require_four
    (fun j => WithLowerSet.toLowerSet (g.retainedPeak (labels j))) ?_
    (g.fold_mark_deleted_support_pair cover)
  intro j k different U first second
  exact g.no_folded_categorical_open_with_same_foot_peaks link peaks before i
    (fun eq => different (labels.injective eq)) (edges j) (edges k) first second

#print axioms floor_of_repeated_support_foot_with_four_peaks

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
