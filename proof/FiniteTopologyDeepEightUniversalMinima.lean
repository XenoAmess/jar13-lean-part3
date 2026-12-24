module

public import FiniteTopologyDeepEightBeatFreeNormalForm

@[expose] public section

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure

private theorem merged_principal_is_categorical {P : Type*} [PartialOrder P]
    (height : HeightLEOne P) {a b c : P} (ha : IsMax a) (hb : IsMax b) (different : a ≠ b)
    (ca : c ≤ a) (cb : c ≤ b) (only : ∀ x, x ≤ a → x ≤ b → x = c) :
    IsCategoricalOpen {z : WithLowerSet P | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  letI : PartialOrder (WithLowerSet P) := inferInstanceAs (PartialOrder P)
  let U : Set (WithLowerSet P) := {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  have cab : c ≠ a := fun eq => different (le_antisymm (eq ▸ cb) (ha (eq ▸ cb)))
  have cbb : c ≠ b := fun eq => different.symm (le_antisymm (eq ▸ ca) (hb (eq ▸ ca)))
  have ban : ¬ b ≤ a := fun edge => different ((hb edge).antisymm edge)
  let value (z : U) : P :=
    if z.val.ofLowerSet = c then c else if z.val.ofLowerSet ≤ a then a else b
  let incl : U →o P := ⟨fun z => z.val.ofLowerSet, fun _ _ h => h⟩
  let constC : U →o P := OrderHom.const U c
  have val_le_top {x y : U} (xy : incl x < incl y) : incl y = a ∨ incl y = b := by
    rcases y.property with le | le
    · rcases lt_or_eq_of_le le with strict | eq
      · exact (height xy strict).elim
      · exact Or.inl eq
    · rcases lt_or_eq_of_le le with strict | eq
      · exact (height xy strict).elim
      · exact Or.inr eq
  have val_mono : Monotone value := by
    intro x y xy
    have le : incl x ≤ incl y := xy
    rcases lt_or_eq_of_le le with strict | eq
    · rcases val_le_top strict with ya | yb
      · have xa : x.val.ofLowerSet ≤ a := le.trans (le_of_eq ya)
        have valY : value y = a := by
          change y.val.ofLowerSet = a at ya
          simp [value, ya, cab.symm]
        rw [valY]
        by_cases xc : x.val.ofLowerSet = c <;> simp [value, xc, xa, ca]
      · have xb : x.val.ofLowerSet ≤ b := le.trans (le_of_eq yb)
        have valY : value y = b := by
          change y.val.ofLowerSet = b at yb
          simp [value, yb, cbb.symm, ban]
        rw [valY]
        by_cases xa : x.val.ofLowerSet ≤ a
        · simp [value, only _ xa xb, cb]
        · have xc : x.val.ofLowerSet ≠ c := fun eq => xa (eq ▸ ca)
          simp [value, xc, xa]
    · have equal : x = y := Subtype.ext (WithLowerSet.ofLowerSet.injective eq)
      exact equal ▸ le_rfl
  let middle : U →o P := ⟨value, val_mono⟩
  have lowToMid (x : U) : incl x ≤ middle x := by
    change x.val.ofLowerSet ≤ value x
    dsimp only [value]
    split
    next same => exact same.le
    next _ =>
      split
      next towardA => exact towardA
      next notA => exact x.property.resolve_left notA
  have cToMid (x : U) : constC x ≤ middle x := by
    change c ≤ value x
    dsimp only [value]
    split
    · exact le_rfl
    · split
      · exact ca
      · exact cb
  have h₁ := lowerSet_homotopic_of_pointwise_le (P := U) (Q := P) incl middle lowToMid
  have h₂ := lowerSet_homotopic_of_pointwise_le (P := U) (Q := P) constC middle cToMid
  have start : (WithLowerSet.map incl).comp (liftLowerSubspace U) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, WithLowerSet P)) := by ext x : 1; rfl
  have finish : (WithLowerSet.map constC).comp (liftLowerSubspace U) =
      const U (WithLowerSet.toLowerSet c) := by ext x : 1; rfl
  have built := (Homotopic.refl (liftLowerSubspace U)).hcomp (h₁.trans h₂.symm)
  rw [start, finish] at built
  exact ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ le h => h.imp le.trans le.trans),
    WithLowerSet.toLowerSet c, built⟩

private theorem maximal_pair_reduces_cover
    {P : Type*} [PartialOrder P] [Fintype P] {a b : P} (ha : IsMax a) (hb : IsMax b) (ne : a ≠ b)
    (categorical : IsCategoricalOpen {z : WithLowerSet P | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}) :
    HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 1) := by
  classical
  let W : Set (WithLowerSet P) := {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  let s := (maxima P).erase b
  have count : s.card = (maxima P).card - 1 := Finset.card_erase_of_mem (mem_maxima.mpr hb)
  let e : s ≃ Fin ((maxima P).card - 1) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans count)
  let U (i : Fin ((maxima P).card - 1)) : Set (WithLowerSet P) :=
    if (e.symm i).val = a then W else Iic (WithLowerSet.toLowerSet (e.symm i).val)
  refine ⟨U, ?_, ?_⟩
  · intro i
    by_cases h : (e.symm i).val = a
    · simpa only [U, ite_eq_left h] using categorical
    · simpa only [U, ite_eq_right h] using principal_downset_is_categorical (e.symm i).val
  · intro x
    obtain ⟨q, hx, hq⟩ := (Set.toFinite (Ici x.ofLowerSet)).exists_maximal ⟨x.ofLowerSet, le_rfl⟩
    have maximal : IsMax q := fun y h => hq (hx.trans h) h
    by_cases eq : q = b
    · let i := e ⟨a, Finset.mem_erase.mpr ⟨ne, mem_maxima.mpr ha⟩⟩
      have hi : (e.symm i).val = a := by simp [i]
      exact ⟨i, by simpa only [U, ite_eq_left hi] using (show x ∈ W from Or.inr (eq ▸ hx))⟩
    · let i := e ⟨q, Finset.mem_erase.mpr ⟨eq, mem_maxima.mpr maximal⟩⟩
      have hi : (e.symm i).val = q := by simp [i]
      refine ⟨i, ?_⟩
      by_cases qa : q = a
      · simpa only [U, hi, ite_eq_left qa] using (show x ∈ W from Or.inl (qa ▸ hx))
      · simpa only [U, hi, ite_eq_right qa] using
          (show x ∈ Iic (WithLowerSet.toLowerSet q) from hx)

/-- In the three-minimum height-one sector, saturated ordinary category
forces the same pair of minimal predecessors below every maximal point. -/
theorem two_universal_minima_of_saturated_height_one
    {P : Type*} [PartialOrder P] [Fintype P]
    (core : NoBeat P) (height : HeightLEOne P)
    (noIso : ∀ p : P, ¬ (IsMin p ∧ IsMax p))
    (three : (minima P).card = 3) (nonzero : 0 < (maxima P).card)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card) :
    ∃ a b : P, IsMin a ∧ IsMin b ∧ a ≠ b ∧
      ∀ x, IsMax x → a < x ∧ b < x := by
  classical
  let N (x : P) := (minima P).filter (fun y => y < x)
  have sub (x) : N x ⊆ minima P := Finset.filter_subset _ _
  have minN (x : P) (maximal : IsMax x) : 2 ≤ (N x).card := by
    obtain ⟨a, b, am, bm, different, ax, bx⟩ :=
      two_minima_below_nonminimal (fun y => (core y).2) x (fun h => noIso x ⟨h, maximal⟩)
    have incl : ({a, b} : Finset P) ⊆ N x := by
      simp [N, Finset.insert_subset_iff, mem_minima.mpr am, mem_minima.mpr bm, ax, bx]
    simpa [different] using Finset.card_le_card incl
  have overlap_not_unique {a b : P} (ha : IsMax a) (hb : IsMax b) (different : a ≠ b) :
      (N a ∩ N b).card ≠ 1 := by
    intro one
    obtain ⟨c, single⟩ := Finset.card_eq_one.mp one
    have hit : c ∈ N a ∩ N b := single.symm ▸ Finset.mem_singleton_self c
    have facts := Finset.mem_inter.mp hit
    have ca : c < a := (Finset.mem_filter.mp facts.1).2
    have cb : c < b := (Finset.mem_filter.mp facts.2).2
    have only (x : P) (xa : x ≤ a) (xb : x ≤ b) : x = c := by
      have aa : x < a := lt_of_le_of_ne xa (fun eq => different.symm ((ha (eq ▸ xb)).antisymm (eq ▸ xb)))
      have bb : x < b := lt_of_le_of_ne xb (fun eq => different ((eq ▸ xa).antisymm (hb (eq ▸ xa))).symm)
      have minimal : IsMin x := by
        intro y yx
        by_contra missing
        exact height (lt_of_le_not_ge yx missing) aa
      have member : x ∈ N a ∩ N b := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_minima.mpr minimal, aa⟩,
         Finset.mem_filter.mpr ⟨mem_minima.mpr minimal, bb⟩⟩
      rwa [single, Finset.mem_singleton] at member
    have chart := merged_principal_is_categorical height ha hb different ca.le cb.le only
    exact ordinary.2 _ (by omega) (maximal_pair_reduces_cover ha hb different chart)
  by_cases existsTwo : ∃ x, IsMax x ∧ (N x).card = 2
  · obtain ⟨x, xMax, xTwo⟩ := existsTwo
    obtain ⟨a, b, different, pair⟩ := Finset.card_eq_two.mp xTwo
    have ha : a ∈ N x := by rw [pair]; simp
    have hb : b ∈ N x := by rw [pair]; simp
    have universal (y : P) (yMax : IsMax y) : N x ⊆ N y := by
      by_cases yThree : (N y).card = 3
      · have full : N y = minima P := Finset.eq_of_subset_of_card_le (sub y) (by omega)
        exact full.symm ▸ sub x
      have two : (N y).card = 2 := by
        have upper := Finset.card_le_card (sub y)
        have lower := minN y yMax
        omega
      by_cases same : N x = N y
      · exact same.subset
      have larger : 2 < (N x ∪ N y).card := by
        by_contra! tooSmall
        have lx : N x = N x ∪ N y :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have ly : N y = N x ∪ N y :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
        exact same (lx.trans ly.symm)
      have unionSub : N x ∪ N y ⊆ minima P := Finset.union_subset (sub x) (sub y)
      have unionTop := Finset.card_le_card unionSub
      have count := Finset.card_union_add_card_inter (N x) (N y)
      have one : (N x ∩ N y).card = 1 := by omega
      exact (overlap_not_unique xMax yMax (fun h => same (congrArg N h)) one).elim
    refine ⟨a, b, mem_minima.mp ((sub x) ha), mem_minima.mp ((sub x) hb), different, ?_⟩
    intro y yMax
    exact ⟨(Finset.mem_filter.mp (universal y yMax ha)).2,
      (Finset.mem_filter.mp (universal y yMax hb)).2⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp nonzero
    obtain ⟨a, b, am, bm, different, _, _⟩ := two_minima_below_nonminimal (fun y => (core y).2)
      x (fun h => noIso x ⟨h, mem_maxima.mp hx⟩)
    refine ⟨a, b, am, bm, different, ?_⟩
    intro y yMax
    have upper := Finset.card_le_card (sub y)
    have lower := minN y yMax
    have notTwo : (N y).card ≠ 2 := fun h => existsTwo ⟨y, yMax, h⟩
    have full : N y = minima P := Finset.eq_of_subset_of_card_le (sub y) (by omega)
    have aMem : a ∈ N y := full.symm ▸ mem_minima.mpr am
    have bMem : b ∈ N y := full.symm ▸ mem_minima.mpr bm
    change a ∈ (minima P).filter (fun z => z < y) at aMem
    change b ∈ (minima P).filter (fun z => z < y) at bMem
    exact ⟨(Finset.mem_filter.mp aMem).2, (Finset.mem_filter.mp bMem).2⟩

#print axioms two_universal_minima_of_saturated_height_one

end FiniteTopology