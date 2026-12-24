module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleStructure
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetPairChartMerge
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologyLSWeakDeletionHighTargetTwoMinimumPairs
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- Two distinct maximal tips remain separated in the antichain branch
when the ordinary category is equal to the number of maxima. -/
theorem two_maxima_separated_of_weakDeletion_four_middle_antichain
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 2) (fewMiddle : (middle C).card ≤ 4)
    (anti : ∀ {u v : C}, IsMiddle u → IsMiddle v → ¬ u < v)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have allBelow {p z : C} (pm : IsMin p) (nonmin : ¬ IsMin z) : p < z :=
    every_minimum_below_of_two_minima core fewMinima pm nonmin
  have an : ¬ IsMin a := fun h => noIsolated a ⟨h, am⟩
  have bn : ¬ IsMin b := fun h => noIsolated b ⟨h, bm⟩
  obtain ⟨p, q, pq, pm, qm, pa, qa⟩ := exists_two_minima_below core an
  have pb := allBelow pm bn
  have qb := allBelow qm bn
  let sup (y : C) := (middle C).filter (· < y)
  have support {z y : C} : z ∈ sup y ↔ IsMiddle z ∧ z < y := by simp [sup, mem_middle]
  have many (y : C) (nonempty : (sup y).Nonempty) : 2 ≤ (sup y).card := by
    obtain ⟨i, hi⟩ := nonempty
    obtain ⟨im, iy⟩ := support.mp hi
    obtain ⟨j, jy, gap⟩ : ∃ j : C, j < y ∧ ¬ j ≤ i := by
      by_contra! greatest
      exact (core y).2 ⟨i, iy, greatest⟩
    have jm : IsMiddle j := ⟨fun jm => gap (allBelow jm im.1).le, fun h => h.not_lt jy⟩
    exact Finset.one_lt_card.mpr ⟨j, support.mpr ⟨jm, jy⟩, i, hi, fun eq => gap eq.le⟩
  have smaller_is_impossible (categorical : IsCategoricalOpen
      {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}) : False := by
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair am bm ab categorical
    have nonzero : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
    exact ordinary.2 _ (by omega) cover
  have strictCommon {z : C} (za : z ≤ a) (zb : z ≤ b) : z < a ∧ z < b := by
    constructor
    · exact lt_of_le_of_ne za (fun eq => ab (le_antisymm (eq ▸ zb) (am (eq ▸ zb))))
    · exact lt_of_le_of_ne zb (fun eq => ab (le_antisymm (bm (eq ▸ za)) (eq ▸ za)))
  have free {y : C} (no : sup y = ∅) (z : C) : ¬ (p < z ∧ z < y) := by
    rintro ⟨pz, zy⟩
    have mem := support.mpr ⟨⟨fun m => m.not_lt pz, fun m => m.not_lt zy⟩, zy⟩
    rw [no] at mem
    simp at mem
  by_cases ea : sup a = ∅
  · exact d.not_categoricalOpen_free_edge_rectangle weak pq ab pm am
      pa pb.le qa.le qb.le (free ea) ha hb
  by_cases eb : sup b = ∅
  · exact d.not_categoricalOpen_free_edge_rectangle weak pq ab.symm pm bm
      pb pa.le qb.le qa.le (free eb) hb ha
  let overlap := sup a ∩ sup b
  by_cases wide : 1 < overlap.card
  · obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.mp wide
    obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
    obtain ⟨ja, jb⟩ := Finset.mem_inter.mp hj
    have im := (support.mp ia).1
    have jm := (support.mp ja).1
    have noTetra {w y z t : C} (wy : w < y) (yz : y < z) (zt : z < t) : False :=
      anti ⟨fun h => h.not_lt wy, fun h => h.not_lt yz⟩
        ⟨fun h => h.not_lt yz, fun h => h.not_lt zt⟩ yz
    exact d.not_categoricalOpen_octahedron weak noTetra pq ij ab
      (allBelow pm im.1) (allBelow pm jm.1) (allBelow qm im.1) (allBelow qm jm.1)
      (support.mp ia).2 (support.mp ib).2 (support.mp ja).2 (support.mp jb).2 ha hb
  by_cases common : overlap.Nonempty
  · obtain ⟨i, hi⟩ := common
    obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
    have greatest (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ i := by
      by_cases zm : IsMin z
      · exact (allBelow zm (support.mp ia).1.1).le
      have zmid : IsMiddle z := ⟨zm, fun h => h.not_lt (strictCommon za zb).1⟩
      have mem : z ∈ overlap := Finset.mem_inter.mpr
        ⟨support.mpr ⟨zmid, (strictCommon za zb).1⟩, support.mpr ⟨zmid, (strictCommon za zb).2⟩⟩
      exact (Finset.card_le_one.mp (by omega) z mem i hi).le
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ab
      (contractible_pair_union_of_greatest_common_lower
        (support.mp ia).2.le (support.mp ib).2.le greatest)
    have nonzero : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
    exact (ordinary.2 _ (by omega) cover).elim
  have overlapEmpty : overlap = ∅ := Finset.not_nonempty_iff_eq_empty.mp common
  have coversMiddle : (sup a ∪ sup b) = middle C := by
    have sub : (sup a ∪ sup b) ⊆ middle C := Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    apply Finset.eq_of_subset_of_card_le sub
    have asize := many a (Finset.nonempty_iff_ne_empty.mpr ea)
    have bsize := many b (Finset.nonempty_iff_ne_empty.mpr eb)
    have sum := Finset.card_union_add_card_inter (sup a) (sup b)
    change _ + overlap.card = _ at sum
    rw [overlapEmpty, Finset.card_empty] at sum
    omega
  have disjointAbove (z : C) (za : z ≤ a) (zb : z ≤ b) : IsMin z := by
    by_contra notMin
    obtain ⟨za', zb'⟩ := strictCommon za zb
    have zm : IsMiddle z := ⟨notMin, fun h => h.not_lt za'⟩
    exact common ⟨z, Finset.mem_inter.mpr ⟨support.mpr ⟨zm, za'⟩,
      support.mpr ⟨zm, zb'⟩⟩⟩
  have noBridge {i j t : C} (ia : i ∈ sup a) (jb : j ∈ sup b) (it : i ≤ t) (jt : j ≤ t) : False :=
    smaller_is_impossible (isCategoricalOpen_pair_union_of_disjoint_upper_bridge
      (fun h h' => (allBelow h h').le) disjointAbove an bn
      (support.mp ia).1.1 (support.mp jb).1.1
      (support.mp ia).2.le (support.mp jb).2.le it jt)
  let side (z : C) := ∃ i ∈ sup a, i ≤ z
  have aSide : side a := by
    obtain ⟨i, ia⟩ := Finset.nonempty_iff_ne_empty.mpr ea
    exact ⟨i, ia, (support.mp ia).2.le⟩
  have bOther : ¬ side b := by
    rintro ⟨i, ia, ib⟩
    exact (support.mp ia).1.1 (disjointAbove i (support.mp ia).2.le ib)
  have keep {z t : C} (zt : z < t) (zn : ¬ IsMin z) : side z ↔ side t := by
    constructor
    · rintro ⟨i, ia, iz⟩
      exact ⟨i, ia, iz.trans zt.le⟩
    · rintro ⟨i, ia, it⟩
      have zm : IsMiddle z := ⟨zn, fun mx => mx.not_lt zt⟩
      have mem := mem_middle.mpr zm
      rw [← coversMiddle] at mem
      rcases Finset.mem_union.mp mem with za | zb
      · exact ⟨z, za, le_rfl⟩
      · exact (noBridge ia zb it zt.le).elim
  exact d.not_categoricalOpen_upper_partition weak pq pm pa.le pb.le qa.le qb.le
    side aSide bOther keep ha hb

end FiniteTopology
