module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetHexagon
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleThreeMinima
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetSuspensionHexagon
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologyObstructionStructure
public import FiniteTopologySharpRiseElementary
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- For a beat-free connected survivor retract with two minima and at most
three middle points, a source categorical chart meets at most two maxima.
If it meets a pair, their two principal ideals form a categorical chart. -/
theorem WeakDeletionOrderRetract.hasCategoricalOpenCover_of_two_minima_three_middle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C]
    (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ y : C, ¬ (IsMin y ∧ IsMax y))
    (fewMinima : (minima C).card ≤ 2) (fewMiddle : (middle C).card ≤ 3)
    (base : C) {cat : Nat} (before : HasCategoricalOpenCover (WithLowerSet P) cat) :
    HasCategoricalOpenCover (WithLowerSet C) cat := by
  classical
  apply diagram.hasCategoricalOpenCover_of_maxima_transfer ?_ before
  intro U categorical
  let inChart (y : C) : Prop := IsMax y ∧ WithLowerSet.toLowerSet (diagram.toSource y) ∈ U
  have allBelow {p z : C} (pm : IsMin p) (nonmin : ¬ IsMin z) : p < z :=
    every_minimum_below_of_two_minima core fewMinima pm nonmin
  have noTetra {p q r s : C} (pq : p < q) (qr : q < r) (rs : r < s) : False :=
    middle_incomparable_of_two_minima_at_most_three_middle core fewMinima fewMiddle
      ⟨fun m => m.not_lt pq, fun m => m.not_lt qr⟩
      ⟨fun m => m.not_lt qr, fun m => m.not_lt rs⟩ qr
  let supp (y : C) := (middle C).filter (· < y)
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
  have unionSubset (a b : C) : supp a ∪ supp b ⊆ middle C :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have pair {a b : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b) :
      2 ≤ (supp a).card ∧ 2 ≤ (supp b).card ∧ (supp a ∩ supp b).card = 1 := by
    obtain ⟨p, q, pq, pm, qm, pa, qa⟩ :=
      exists_two_minima_below core (fun h => noIsolated a ⟨h, ha.1⟩)
    have pb := allBelow pm (fun h => noIsolated b ⟨h, hb.1⟩)
    have qb := allBelow qm (fun h => noIsolated b ⟨h, hb.1⟩)
    have free {y : C} (no : ¬ (supp y).Nonempty) (z : C) : ¬ (p < z ∧ z < y) := by
      rintro ⟨pz, zy⟩
      exact no ⟨z, supported.mpr ⟨⟨fun m => m.not_lt pz, fun m => m.not_lt zy⟩, zy⟩⟩
    have positiveA : (supp a).Nonempty :=
      Classical.byContradiction fun no => diagram.not_categoricalOpen_free_edge_rectangle
        weak pq ab pm ha.1 pa pb.le qa.le qb.le (free no) ha.2 hb.2 categorical
    have positiveB : (supp b).Nonempty :=
      Classical.byContradiction fun no => diagram.not_categoricalOpen_free_edge_rectangle
        weak pq ab.symm pm hb.1 pb pa.le qb.le qa.le (free no) hb.2 ha.2 categorical
    have first := many a positiveA
    have second := many b positiveB
    have atMost : (supp a ∩ supp b).card ≤ 1 := by
      by_contra! large
      obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.mp large
      obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
      obtain ⟨ja, jb⟩ := Finset.mem_inter.mp hj
      have im := (supported.mp ia).1
      have jm := (supported.mp ja).1
      exact diagram.not_categoricalOpen_octahedron weak noTetra pq ij ab
        (allBelow pm im.1) (allBelow pm jm.1) (allBelow qm im.1) (allBelow qm jm.1)
        (supported.mp ia).2 (supported.mp ib).2 (supported.mp ja).2 (supported.mp jb).2
        ha.2 hb.2 categorical
    have unionSmall := (Finset.card_le_card (unionSubset a b)).trans fewMiddle
    have sum := Finset.card_union_add_card_inter (supp a) (supp b)
    exact ⟨first, second, by omega⟩
  have noTriple {a b c : C} (ha : inChart a) (hb : inChart b) (hc : inChart c)
      (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) : False := by
    obtain ⟨aa, bb, abOne⟩ := pair ha hb ab
    obtain ⟨_, cc, bcOne⟩ := pair hb hc bc
    obtain ⟨_, _, caOne⟩ := pair hc ha ca
    have abUnion : supp a ∪ supp b = middle C := by
      apply Finset.eq_of_subset_of_card_le (unionSubset a b)
      have sum := Finset.card_union_add_card_inter (supp a) (supp b)
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (supp a ∩ supp b).card)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (supp b ∩ supp c).card)
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (supp c ∩ supp a).card)
    obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
    obtain ⟨jb, jc⟩ := Finset.mem_inter.mp hj
    obtain ⟨kc, ka⟩ := Finset.mem_inter.mp hk
    have commonEmpty (z : C) (za : z ∈ supp a) (zb : z ∈ supp b) (zc : z ∈ supp c) : False := by
      have pos : 0 < ((supp c).erase z).card := by rw [Finset.card_erase_of_mem zc]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp pos
      obtain ⟨notZ, wc⟩ := Finset.mem_erase.mp hw
      have wM : w ∈ middle C := (Finset.filter_subset _ _) wc
      rw [← abUnion] at wM
      rcases Finset.mem_union.mp wM with wa | wb
      · exact notZ (Finset.card_le_one.mp caOne.le w (Finset.mem_inter.mpr ⟨wc, wa⟩)
          z (Finset.mem_inter.mpr ⟨zc, za⟩))
      · exact notZ (Finset.card_le_one.mp bcOne.le w (Finset.mem_inter.mpr ⟨wb, wc⟩)
          z (Finset.mem_inter.mpr ⟨zb, zc⟩))
    have ij : i ≠ j := fun eq => commonEmpty i ia ib (eq.symm ▸ jc)
    have ik : i ≠ k := fun eq => commonEmpty i ia ib (eq.symm ▸ kc)
    obtain ⟨p, q, pq, pm, qm, _, _⟩ :=
      exists_two_minima_below core (fun h => noIsolated a ⟨h, ha.1⟩)
    have im := (supported.mp ia).1
    have jm := (supported.mp jb).1
    have km := (supported.mp kc).1
    exact diagram.not_categoricalOpen_suspension_hexagon weak noTetra pq ij ik ab
      (allBelow pm im.1) (allBelow pm jm.1) (allBelow pm km.1)
      (allBelow qm im.1) (allBelow qm jm.1) (allBelow qm km.1)
      (supported.mp ia).2 (supported.mp ib).2 (supported.mp jb).2 (supported.mp jc).2
      (supported.mp kc).2 (supported.mp ka).2 ha.2 hb.2 hc.2 categorical
  by_cases pairPresent : ∃ a b, inChart a ∧ inChart b ∧ a ≠ b
  · obtain ⟨a, b, ha, hb, ab⟩ := pairPresent
    obtain ⟨_, _, one⟩ := pair ha hb ab
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (supp a ∩ supp b).card)
    obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
    have im := (supported.mp ia).1
    have greatest (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ i := by
      have za' : z < a := lt_of_le_of_ne za (fun eq => ab (le_antisymm (eq ▸ zb) (ha.1 (eq ▸ zb))))
      have zb' : z < b := lt_of_le_of_ne zb (fun eq => ab (le_antisymm (hb.1 (eq ▸ za)) (eq ▸ za)))
      by_cases zm : IsMin z
      · exact (allBelow zm im.1).le
      · have zmid : IsMiddle z := ⟨zm, fun h => h.not_lt za'⟩
        have hz : z ∈ supp a ∩ supp b :=
          Finset.mem_inter.mpr ⟨supported.mpr ⟨zmid, za'⟩, supported.mpr ⟨zmid, zb'⟩⟩
        exact (Finset.card_le_one.mp one.le z hz i hi).le
    let W : Set C := {z | z ≤ a ∨ z ≤ b}
    have lower : IsLowerSet W := fun _ _ le mem => mem.imp le.trans le.trans
    have chart := categorical_lower_subtype_of_contractible W lower
      (contractible_pair_union_of_greatest_common_lower
        (supported.mp ia).2.le (supported.mp ib).2.le greatest)
    refine ⟨_, chart, fun y ym hy => ?_⟩
    change y ≤ a ∨ y ≤ b
    by_cases ya : y = a
    · exact Or.inl ya.le
    by_cases yb : y = b
    · exact Or.inr yb.le
    exact (noTriple ha hb ⟨ym, hy⟩ ab (fun eq => yb eq.symm) ya).elim
  · by_cases present : ∃ a, inChart a
    · obtain ⟨a, ha⟩ := present
      refine ⟨_, DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet a), fun y ym hy => ?_⟩
      have ya : y = a := Classical.byContradiction fun diff => pairPresent ⟨y, a, ⟨ym, hy⟩, ha, diff⟩
      exact ya.le
    · exact ⟨_, DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet base),
        fun y ym hy => (present ⟨y, ym, hy⟩).elim⟩

end FiniteTopology
