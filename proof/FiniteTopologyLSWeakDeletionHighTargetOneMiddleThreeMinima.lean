module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetHexagon
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddle
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleTight
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyObstructionStructure
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

private theorem some_minimum_outside_middle
    {C : Type v} [PartialOrder C] [Finite C] (core : NoBeat C)
    {m : C} (only : ∀ y, IsMiddle y → y = m) {y : C} (edge : m < y) :
    ∃ r : C, IsMin r ∧ r < y ∧ ¬ r ≤ m := by
  obtain ⟨r, ry, gap⟩ : ∃ r : C, r < y ∧ ¬ r ≤ m := by
    by_contra! no
    exact (core y).2 ⟨m, edge, no⟩
  have rm : IsMin r := Classical.byContradiction fun notMin =>
    gap (only r ⟨notMin, fun maximal => maximal.not_lt ry⟩).le
  exact ⟨r, rm, ry, gap⟩

theorem common_minimum_of_at_most_three_minima
    {C : Type v} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (few : (minima C).card ≤ 3) {a b : C}
    (an : ¬ IsMin a) (bn : ¬ IsMin b) :
    ∃ p, IsMin p ∧ p < a ∧ p < b := by
  classical
  let low (z : C) := (minima C).filter (· < z)
  have many {z : C} (zn : ¬ IsMin z) : 2 ≤ (low z).card := by
    obtain ⟨p, q, different, pm, qm, pz, qz⟩ := exists_two_minima_below core zn
    exact card_two_of_mem_distinct (Finset.mem_filter.mpr ⟨mem_minima.mpr pm, pz⟩)
      (Finset.mem_filter.mpr ⟨mem_minima.mpr qm, qz⟩) different
  have union : (low a ∪ low b).card ≤ (minima C).card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have sum := Finset.card_union_add_card_inter (low a) (low b)
  have left := many an
  have right := many bn
  obtain ⟨p, both⟩ := Finset.card_pos.mp (by omega : 0 < (low a ∩ low b).card)
  obtain ⟨pa, pb⟩ := Finset.mem_inter.mp both
  exact ⟨p, mem_minima.mp (Finset.mem_filter.mp pa).1,
    (Finset.mem_filter.mp pa).2, (Finset.mem_filter.mp pb).2⟩

/-- With at most three minima and a unique middle point, each source
categorical cover induces another one of the same size for the retract. -/
theorem hasCategoricalOpenCover_of_weakDeletion_retract_one_middle_three_minima
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ y : C, ¬ (IsMin y ∧ IsMax y))
    (few : (minima C).card ≤ 3) (m : C) (mm : IsMiddle m)
    (only : ∀ y, IsMiddle y → y = m)
    {k : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) k) :
    HasCategoricalOpenCover (WithLowerSet C) k := by
  classical
  obtain ⟨p, q, pq, pm, qm, pM, qM⟩ := exists_two_minima_below core mm.1
  obtain ⟨v, mv⟩ := not_isMax_iff.mp mm.2
  obtain ⟨r, rm, _, gap⟩ := some_minimum_outside_middle core only mv
  have pr : p ≠ r := fun eq => gap (eq ▸ pM.le)
  have qr : q ≠ r := fun eq => gap (eq ▸ qM.le)
  have allMinima {y : C} (edge : m < y) (s : C) (sm : IsMin s) : s < y := by
    obtain ⟨h, hm, hy, hmGap⟩ := some_minimum_outside_middle core only edge
    have same := one_of_three_minima few pm qm rm hm pq pr qr
    have hr : h = r := (same.resolve_left (fun eq => hmGap (eq.symm ▸ pM.le))).resolve_left
      (fun eq => hmGap (eq.symm ▸ qM.le))
    rcases one_of_three_minima few pm qm rm sm pq pr qr with sp | sq | sr
    · exact sp.symm ▸ pM.trans edge
    · exact sq.symm ▸ qM.trans edge
    · exact sr.symm ▸ hr ▸ hy
  have free (p z : C) (no : ¬ (p < m ∧ m < z)) (y : C) : ¬ (p < y ∧ y < z) :=
    fun ⟨py, yz⟩ =>
      have ym : IsMiddle y := ⟨fun h => h.not_lt py, fun h => h.not_lt yz⟩
      no ⟨(only y ym) ▸ py, (only y ym) ▸ yz⟩
  apply diagram.hasCategoricalOpenCover_of_maxima_transfer _ cover
  intro U categorical
  let inChart (y : C) := IsMax y ∧ WithLowerSet.toLowerSet (diagram.toSource y) ∈ U
  have pair {a b : C} (ha : inChart a) (hb : inChart b) (ne : a ≠ b) :
      ¬ m < a ∧ ¬ m < b ∧ ∃ p, IsMin p ∧ p < a ∧ p < b ∧
        ∀ z, z ≤ a → z ≤ b → z ≤ p := by
    have offline {a b : C} (ha : inChart a) (hb : inChart b) (ne : a ≠ b) : ¬ m < a := by
      intro ma
      by_cases mb : m < b
      · exact diagram.not_categoricalOpen_free_edge_rectangle weak pr.symm ne rm ha.1
          (allMinima ma r rm) (allMinima mb r rm).le (pM.trans ma).le (pM.trans mb).le
          (free r a (fun h => gap h.1.le)) ha.2 hb.2 categorical
      · obtain ⟨u, w, uw, um, wm, ub, wb⟩ :=
          exists_two_minima_below core (fun h => noIsolated b ⟨h, hb.1⟩)
        exact diagram.not_categoricalOpen_free_edge_rectangle weak uw ne.symm um hb.1
          ub (allMinima ma u um).le wb.le (allMinima ma w wm).le
          (free u b (fun h => mb h.2)) hb.2 ha.2 categorical
    have ma := offline ha hb ne
    have mb := offline hb ha ne.symm
    obtain ⟨u, um, ua, ub⟩ := common_minimum_of_at_most_three_minima core few
      (fun h => noIsolated _ ⟨h, ha.1⟩) (fun h => noIsolated _ ⟨h, hb.1⟩)
    refine ⟨ma, mb, u, um, ua, ub, fun z za zb => ?_⟩
    by_cases same : z = u
    · exact same.le
    · exact (diagram.not_categoricalOpen_free_edge_rectangle weak (fun eq => same eq.symm) ne um ha.1
        ua ub.le za zb (free u a (fun h => ma h.2)) ha.2 hb.2 categorical).elim
  have noTriple {a b c : C} (ha : inChart a) (hb : inChart b) (hc : inChart c)
      (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) : False := by
    obtain ⟨ma, _, p, pm, pa, pb, pGreat⟩ := pair ha hb ab
    obtain ⟨_, _, q, qm, qb, qc, qGreat⟩ := pair hb hc bc
    obtain ⟨_, _, r, rm, rc, ra, rGreat⟩ := pair hc ha ca
    have noCommon (z : C) (zm : IsMin z) (za : z < a) (zb : z < b) (zc : z < c) : False := by
      have findApart {y : C} (edge : z < y) : ∃ w, IsMin w ∧ w < y ∧ w ≠ z := by
        obtain ⟨i, j, different, im, jm, iy, jy⟩ :=
          exists_two_minima_below core (fun h => h.not_lt edge)
        by_cases eq : i = z
        · exact ⟨j, jm, jy, fun e => different (eq.trans e.symm)⟩
        · exact ⟨i, im, iy, eq⟩
      obtain ⟨u, um, ua, uz⟩ := findApart za
      obtain ⟨v, vm, vb, vz⟩ := findApart zb
      obtain ⟨w, wm, wc, wz⟩ := findApart zc
      have zp : z = p := le_antisymm (pGreat z za.le zb.le) (pm (pGreat z za.le zb.le))
      have zq : z = q := le_antisymm (qGreat z zb.le zc.le) (qm (qGreat z zb.le zc.le))
      have zr : z = r := le_antisymm (rGreat z zc.le za.le) (rm (rGreat z zc.le za.le))
      have uv : u ≠ v := fun eq =>
        have le : u ≤ z := zp.symm ▸ pGreat u ua.le (eq.symm ▸ vb.le)
        uz (le_antisymm le (zm le))
      have uw : u ≠ w := fun eq =>
        have le : u ≤ z := zr.symm ▸ rGreat u (eq.symm ▸ wc.le) ua.le
        uz (le_antisymm le (zm le))
      have vw : v ≠ w := fun eq =>
        have le : v ≤ z := zq.symm ▸ qGreat v vb.le (eq.symm ▸ wc.le)
        vz (le_antisymm le (zm le))
      rcases one_of_three_minima few zm um vm wm uz.symm vz.symm uv with e | e | e
      · exact wz e
      · exact uw e.symm
      · exact vw e.symm
    have pq : p ≠ q := fun e => noCommon p pm pa pb (e.symm ▸ qc)
    have pr : p ≠ r := fun e => noCommon p pm pa pb (e.symm ▸ rc)
    exact diagram.not_categoricalOpen_free_edge_hexagon weak pq pr ab pm ha.1
      pa pb.le qb.le qc.le rc.le ra.le (free p a (fun e => ma e.2))
      ha.2 hb.2 hc.2 categorical
  by_cases pairPresent : ∃ a b, inChart a ∧ inChart b ∧ a ≠ b
  · obtain ⟨a, b, ha, hb, ab⟩ := pairPresent
    obtain ⟨_, _, center, _, ca, cb, greatest⟩ := pair ha hb ab
    let W : Set C := {z | z ≤ a ∨ z ≤ b}
    have lower : IsLowerSet W := fun _ _ le mem => mem.imp le.trans le.trans
    have chart := categorical_lower_subtype_of_contractible W lower
      (contractible_pair_union_of_greatest_common_lower ca.le cb.le greatest)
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
    · exact ⟨_, DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet m),
        fun y ym hy => (present ⟨y, ym, hy⟩).elim⟩

end FiniteTopology
