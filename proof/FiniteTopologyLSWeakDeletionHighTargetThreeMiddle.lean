module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetRetractBoundary
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyObstructionStructure
public import FiniteTopologySmallLSComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

theorem every_minimum_below_of_two_minima
    {C : Type v} [PartialOrder C] [Fintype C] (core : NoBeat C) (few : (minima C).card ≤ 2)
    {p y : C} (pm : IsMin p) (nonmin : ¬ IsMin y) : p < y := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨q, r, qr, qm, rm, qy, ry⟩ := exists_two_minima_below core nonmin
  have three := card_three_of_mem_distinct (mem_minima.mpr pm)
    (mem_minima.mpr qm) (mem_minima.mpr rm)
    (fun eq => no (eq.symm ▸ qy)) (fun eq => no (eq.symm ▸ ry)) qr
  omega

theorem middle_incomparable_of_two_minima_at_most_three_middle
    {C : Type v} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (fewMinima : (minima C).card ≤ 2) (fewMiddle : (middle C).card ≤ 3)
    {i j : C} (im : IsMiddle i) (jm : IsMiddle j) : ¬ i < j := by
  classical
  intro ij
  obtain ⟨k, kj, noLe⟩ : ∃ k : C, k < j ∧ ¬ k ≤ i := by
    by_contra! none
    exact (core j).2 ⟨i, ij, none⟩
  have km : IsMiddle k := ⟨fun km =>
    noLe (every_minimum_below_of_two_minima core fewMinima km im.1).le, fun h => h.not_lt kj⟩
  have ki : k ≠ i := fun same => noLe same.le
  have complete {w : C} (wm : IsMiddle w) : w = i ∨ w = j ∨ w = k := by
    by_contra! other
    have subset : ({w, i, j, k} : Finset C) ⊆ middle C := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact mem_middle.mpr wm
      · exact mem_middle.mpr im
      · exact mem_middle.mpr jm
      · exact mem_middle.mpr km
    have card : ({w, i, j, k} : Finset C).card = 4 := by
      simp [Finset.card_insert_of_notMem, other.1, other.2.1, other.2.2, ij.ne, ki.symm, kj.ne.symm]
    have less := Finset.card_le_card subset
    omega
  obtain ⟨t, jt⟩ := not_isMax_iff.mp jm.2
  refine (core t).2 ⟨j, jt, fun w wt => ?_⟩
  by_cases wm : IsMin w
  · exact (every_minimum_below_of_two_minima core fewMinima wm jm.1).le
  · rcases complete ⟨wm, fun h => h.not_lt wt⟩ with rfl | rfl | rfl
    · exact ij.le
    · exact le_rfl
    · exact kj.le

/-- Two minima and at most three middle points suffice to transfer the
maximal-pair obstruction at tight ordinary category. -/
theorem two_maxima_separated_of_weakDeletion_retract_two_minima_three_middle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C]
    (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    (core : NoBeat C) (noIsolated : ∀ y : C, ¬ (IsMin y ∧ IsMax y))
    (fewMinima : (minima C).card ≤ 2) (fewMiddle : (middle C).card ≤ 3)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (diagram.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (diagram.toSource b) ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  have allBelow {p z : C} (pm : IsMin p) (nonmin : ¬ IsMin z) : p < z :=
    every_minimum_below_of_two_minima core fewMinima pm nonmin
  have noTetra {p q r s : C} (pq : p < q) (qr : q < r) (rs : r < s) : False :=
    middle_incomparable_of_two_minima_at_most_three_middle core fewMinima fewMiddle
      ⟨fun m => m.not_lt pq, fun m => m.not_lt qr⟩
      ⟨fun m => m.not_lt qr, fun m => m.not_lt rs⟩ qr
  let supp (y : C) := (middle C).filter (· < y)
  let common := supp a ∩ supp b
  have supported {z y : C} : z ∈ supp y ↔ IsMiddle z ∧ z < y := by
    simp [supp, mem_middle]
  have many (y : C) (nonempty : (supp y).Nonempty) : 2 ≤ (supp y).card := by
    obtain ⟨i, hi⟩ := nonempty
    obtain ⟨im, iy⟩ := supported.mp hi
    obtain ⟨j, jy, gap⟩ : ∃ j : C, j < y ∧ ¬ j ≤ i := by
      by_contra! greatest
      exact (core y).2 ⟨i, iy, greatest⟩
    have jm : IsMiddle j := ⟨fun jm => gap (allBelow jm im.1).le, fun h => h.not_lt jy⟩
    exact Finset.one_lt_card.mpr ⟨j, supported.mpr ⟨jm, jy⟩, i, hi, fun eq => gap eq.le⟩
  obtain ⟨p, q, pq, pm, qm, pa, qa⟩ :=
    exists_two_minima_below core (fun h => noIsolated a ⟨h, am⟩)
  have pb := allBelow pm (fun h => noIsolated b ⟨h, bm⟩)
  have qb := allBelow qm (fun h => noIsolated b ⟨h, bm⟩)
  by_cases large : 1 < common.card
  · obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.mp large
    obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
    obtain ⟨ja, jb⟩ := Finset.mem_inter.mp hj
    have im := (supported.mp ia).1
    have jm := (supported.mp ja).1
    exact diagram.not_categoricalOpen_octahedron weak noTetra pq ij ab
      (allBelow pm im.1) (allBelow pm jm.1) (allBelow qm im.1) (allBelow qm jm.1)
      (supported.mp ia).2 (supported.mp ib).2 (supported.mp ja).2 (supported.mp jb).2 ha hb
  · by_cases hasCommon : common.Nonempty
    · obtain ⟨i, hi⟩ := hasCommon
      obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
      have one : common.card ≤ 1 := by omega
      have maxCommon (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ i := by
        have za' : z < a := lt_of_le_of_ne za (fun eq => ab (le_antisymm (eq ▸ zb) (am (eq ▸ zb))))
        have zb' : z < b := lt_of_le_of_ne zb (fun eq => ab (le_antisymm (bm (eq ▸ za)) (eq ▸ za)))
        by_cases zm : IsMin z
        · exact (allBelow zm (supported.mp ia).1.1).le
        · have zmid : IsMiddle z := ⟨zm, fun maximal => maximal.not_lt za'⟩
          have zz : z ∈ common := Finset.mem_inter.mpr
            ⟨supported.mpr ⟨zmid, za'⟩, supported.mpr ⟨zmid, zb'⟩⟩
          exact (Finset.card_le_one.mp one z zz i hi).le
      have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ab
        (contractible_pair_union_of_greatest_common_lower (supported.mp ia).2.le (supported.mp ib).2.le maxCommon)
      have positive : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
      exact (ordinary.2 _ (by omega) cover).elim
    · have empty : common = ∅ := Finset.not_nonempty_iff_eq_empty.mp hasCommon
      have oneEmpty : supp a = ∅ ∨ supp b = ∅ := by
        apply Classical.byContradiction
        intro neither
        have cardA := many a (Finset.nonempty_iff_ne_empty.mpr (fun h => neither (Or.inl h)))
        have cardB := many b (Finset.nonempty_iff_ne_empty.mpr (fun h => neither (Or.inr h)))
        have unionSmall : (supp a ∪ supp b).card ≤ 3 :=
          (Finset.card_le_card (Finset.union_subset
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans fewMiddle
        have sum := Finset.card_union_add_card_inter (supp a) (supp b)
        change _ + common.card = _ at sum
        rw [empty, Finset.card_empty] at sum
        omega
      have free {y : C} (no : supp y = ∅) (z : C) : ¬ (p < z ∧ z < y) := by
        rintro ⟨pz, zy⟩
        have mem := supported.mpr ⟨⟨fun m => m.not_lt pz, fun m => m.not_lt zy⟩, zy⟩
        rw [no] at mem
        simp at mem
      rcases oneEmpty with ea | eb
      · exact diagram.not_categoricalOpen_free_edge_rectangle weak pq ab pm am
          pa pb.le qa.le qb.le (free ea) ha hb
      · exact diagram.not_categoricalOpen_free_edge_rectangle weak pq ab.symm pm bm
          pb pa.le qb.le qa.le (free eb) hb ha

end FiniteTopology
