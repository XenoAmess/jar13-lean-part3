module

public import FiniteTopologyR865NoTwoCoverAtNinePointSourceCore
public import FiniteTopologyLSDepthTwoExtremalModel
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyModernSharpDropProof
import all FiniteTopologyLSDiscreteMaxima
import all FiniteTopologyStructure

@[expose] public section

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure
open private not_isolated_of_connected minima_card_ge_two card_two_of_mem_distinct
  card_three_of_mem_distinct ObstructionStructure.level_card_sum categoricalOpen_image
  bipartiteTwoBase_discrete from FiniteTopologyModernSharpDropProof
open private DiscreteMaxima.principal_lower_categorical from FiniteTopologyLSDiscreteMaxima
open private exists_maximal_above from FiniteTopologyStructure
universe u

section MaximalPair
variable {P : Type*} [PartialOrder P]

private def lowerSubtypeMap (A : Set P) : WithLowerSet A → WithLowerSet P :=
  fun x => WithLowerSet.toLowerSet (WithLowerSet.ofLowerSet x).val

private theorem lowerSubtypeMap_openEmbedding (A : Set P) (hA : IsLowerSet A) :
    IsOpenEmbedding (lowerSubtypeMap A) := by
  let inclusion : A →o P := ⟨Subtype.val, fun _ _ h => h⟩
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (WithLowerSet.map inclusion).continuous
  · intro x y eq
    exact WithLowerSet.ofLowerSet.injective (Subtype.ext (WithLowerSet.toLowerSet.injective eq))
  · intro U hU
    apply Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr
    intro y x hxy
    rintro ⟨z, hz, rfl⟩
    have hx : WithLowerSet.ofLowerSet x ∈ A :=
      hA (show WithLowerSet.ofLowerSet x ≤ (WithLowerSet.ofLowerSet z).val from hxy)
        (WithLowerSet.ofLowerSet z).property
    let w : WithLowerSet A := WithLowerSet.toLowerSet ⟨WithLowerSet.ofLowerSet x, hx⟩
    exact ⟨w, (Topology.IsLowerSet.isOpen_iff_isLowerSet.mp hU) (show w ≤ z from hxy) hz, rfl⟩

private theorem categorical_lower_subtype_of_contractible (W : Set P) (lower : IsLowerSet W)
    (contractible : ContractibleSpace (WithLowerSet W)) :
    IsCategoricalOpen {z : WithLowerSet P | z.ofLowerSet ∈ W} := by
  obtain ⟨p, hp⟩ := (contractible_iff_id_nullhomotopic _).mp contractible
  let i : C((Set.univ : Set (WithLowerSet W)), WithLowerSet W) := ⟨Subtype.val, continuous_subtype_val⟩
  have whole : IsCategoricalOpen (univ : Set (WithLowerSet W)) :=
    ⟨isOpen_univ, p, (Homotopic.refl i).hcomp hp⟩
  have image : lowerSubtypeMap W '' (univ : Set (WithLowerSet W)) =
      {z : WithLowerSet P | z.ofLowerSet ∈ W} := by
    ext z
    constructor
    · rintro ⟨y, _, rfl⟩
      exact (WithLowerSet.ofLowerSet y).property
    · intro hz
      exact ⟨WithLowerSet.toLowerSet ⟨z.ofLowerSet, hz⟩, mem_univ _, rfl⟩
  rw [← image]
  exact categoricalOpen_image (lowerSubtypeMap_openEmbedding W lower) whole

/-- A contractible union of the principal opens of two distinct maxima
lets one replace the two charts by a single chart. -/
theorem hasCategoricalOpenCover_one_fewer_than_maxima_of_pair {P : Type*}
    [PartialOrder P] [Fintype P] {a b : P} (ha : IsMax a) (hb : IsMax b) (ne : a ≠ b)
    (contractible : ContractibleSpace (WithLowerSet {x : P // x ≤ a ∨ x ≤ b})) :
    HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 1) := by
  classical
  let W : Set P := {x | x ≤ a ∨ x ≤ b}
  have lower : IsLowerSet W := fun x y order member => member.imp order.trans order.trans
  let s := (maxima P).erase b
  have count : s.card = (maxima P).card - 1 := Finset.card_erase_of_mem (mem_maxima.mpr hb)
  let e : s ≃ Fin ((maxima P).card - 1) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans count)
  let U (i : Fin ((maxima P).card - 1)) : Set (WithLowerSet P) :=
    if (e.symm i).val = a then {x | x.ofLowerSet ∈ W}
    else Iic (WithLowerSet.toLowerSet (e.symm i).val)
  refine ⟨U, ?_, ?_⟩
  · intro i
    by_cases h : (e.symm i).val = a
    · simpa only [U, if_pos h] using categorical_lower_subtype_of_contractible W lower contractible
    · simpa only [U, if_neg h] using
        DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet (e.symm i).val)
  · intro x
    obtain ⟨q, hx, maximal⟩ := exists_maximal_above x.ofLowerSet
    by_cases eq : q = b
    · let i := e ⟨a, Finset.mem_erase.mpr ⟨ne, mem_maxima.mpr ha⟩⟩
      have hi : (e.symm i).val = a := by simp [i]
      exact ⟨i, by simpa only [U, if_pos hi] using (show x ∈ {z : WithLowerSet P | z.ofLowerSet ∈ W} from Or.inr (eq ▸ hx))⟩
    · let i := e ⟨q, Finset.mem_erase.mpr ⟨eq, mem_maxima.mpr maximal⟩⟩
      have hi : (e.symm i).val = q := by simp [i]
      refine ⟨i, ?_⟩
      by_cases qa : q = a
      · simpa only [U, hi, if_pos qa] using (show x ∈ {z : WithLowerSet P | z.ofLowerSet ∈ W} from Or.inl (qa ▸ hx))
      · simpa only [U, hi, if_neg qa] using
          (show x ∈ Iic (WithLowerSet.toLowerSet q) from hx)

#print axioms hasCategoricalOpenCover_one_fewer_than_maxima_of_pair
end MaximalPair

theorem not_categoricalOpen_of_common_lower_pair {P : Type*} [PartialOrder P] [Finite P]
    (height : HeightLEOne P) {U : Set (WithLowerSet P)}
    {a b x y : P} (ab : a ≠ b) (xy : x ≠ y) (xa : x < a) (xb : x < b)
    (ya : y < a) (yb : y < b)
    (ha : WithLowerSet.toLowerSet a ∈ U) (hb : WithLowerSet.toLowerSet b ∈ U) :
    ¬ IsCategoricalOpen U := by
  intro categorical
  let R : Set P := {q | q = a ∨ q = b ∨ q = x ∨ q = y}
  have left : a ∈ R := Or.inl rfl
  have right : b ∈ R := Or.inr (Or.inl rfl)
  have bottom₁ : x ∈ R := Or.inr (Or.inr (Or.inl rfl))
  have bottom₂ : y ∈ R := Or.inr (Or.inr (Or.inr rfl))
  refine not_categoricalOpen_of_height_one_cycle (fun ab bc => height ab bc) (R := R) ?_ ?_
    ⟨a, left, b, right, ab⟩ categorical
  · have lower := IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1
    rintro q (rfl | rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact lower xa.le ha
    · exact lower ya.le ha
  · rintro q (rfl | rfl | rfl | rfl)
    · exact ⟨x, bottom₁, y, bottom₂, xy, Or.inr ⟨xa, ya⟩⟩
    · exact ⟨x, bottom₁, y, bottom₂, xy, Or.inr ⟨xb, yb⟩⟩
    · exact ⟨a, left, b, right, ab, Or.inl ⟨xa, xb⟩⟩
    · exact ⟨a, left, b, right, ab, Or.inl ⟨ya, yb⟩⟩

/-- If every two distinct maxima have two distinct common strict predecessors
in a finite height-one order, its ordinary category equals its maxima count. -/
theorem ordinaryCategory_eq_maxima_of_common_lower_pairs
    (P : Type*) [PartialOrder P] [Fintype P] (height : HeightLEOne P)
    (square : ∀ a b : P, IsMax a → IsMax b → a ≠ b →
      ∃ x y : P, x ≠ y ∧ x < a ∧ x < b ∧ y < a ∧ y < b) :
    HasOrdinaryCategory (WithLowerSet P) (maxima P).card := by
  classical
  refine ⟨hasCategoricalOpenCover_maxima P, ?_⟩
  rintro d hd ⟨U, categorical, cover⟩
  choose index mem using fun a : maxima P => cover (WithLowerSet.toLowerSet a.val)
  have inj : Function.Injective index := by
    intro a b same
    by_contra different
    have diff : a.val ≠ b.val := fun eq => different (Subtype.ext eq)
    obtain ⟨x, y, ne, xa, xb, ya, yb⟩ := square a.val b.val (mem_maxima.mp a.property)
      (mem_maxima.mp b.property) diff
    exact not_categoricalOpen_of_common_lower_pair height diff ne xa xb ya yb
      (mem a) (same.symm ▸ mem b) (categorical (index a))
  have count := Fintype.card_le_of_injective index inj
  simp only [Fintype.card_coe, Fintype.card_fin] at count
  omega

private theorem contractible_pair_union_of_unique_common_lower
    {P : Type u} [PartialOrder P] {a b p : P} (pa : p ≤ a) (pb : p ≤ b)
    (unique : ∀ x : P, x ≤ a → x ≤ b → x = p) :
    ContractibleSpace (WithLowerSet {x : P // x ≤ a ∨ x ≤ b}) := by
  classical
  let W := {x : P // x ≤ a ∨ x ≤ b}
  let left : W := ⟨a, Or.inl le_rfl⟩
  let right : W := ⟨b, Or.inr le_rfl⟩
  let center : W := ⟨p, Or.inl pa⟩
  let q (x : W) : W := if x.val ≤ a then
    if x.val ≤ b then center else left
    else right
  have centerLeft : center ≤ left := pa
  have centerRight : center ≤ right := pb
  have raised (x : W) : x ≤ q x := by
    by_cases xa : x.val ≤ a
    · by_cases xb : x.val ≤ b
      · simpa only [q, if_pos xa, if_pos xb] using (Subtype.ext (unique x.val xa xb) : x = center).le
      · simpa only [q, if_pos xa, if_neg xb] using (show x ≤ left from xa)
    · simpa only [q, if_neg xa] using (show x ≤ right from x.property.resolve_left xa)
  have aboveCenter (x : W) : center ≤ q x := by
    by_cases xa : x.val ≤ a
    · by_cases xb : x.val ≤ b
      · simpa only [q, if_pos xa, if_pos xb] using (le_rfl : center ≤ center)
      · simpa only [q, if_pos xa, if_neg xb] using centerLeft
    · simpa only [q, if_neg xa] using centerRight
  let f : W →o W := ⟨q, by
    intro x y h
    change x.val ≤ y.val at h
    by_cases ya : y.val ≤ a
    · have xa := h.trans ya
      by_cases yb : y.val ≤ b
      · simp [q, ya, yb, xa, h.trans yb]
      · by_cases xb : x.val ≤ b
        · simpa only [q, if_pos ya, if_neg yb, if_pos xa, if_pos xb] using centerLeft
        · simp [q, ya, yb, xa, xb]
    · have xb := h.trans (y.property.resolve_left ya)
      by_cases xa : x.val ≤ a
      · simpa only [q, if_neg ya, if_pos xa, if_pos xb] using centerRight
      · simp [q, ya, xa]⟩
  have up := lowerSet_homotopic_of_pointwise_le (OrderHom.id : W →o W) f raised
  have down := lowerSet_homotopic_of_pointwise_le (OrderHom.const W center) f aboveCenter
  have mapConst : WithLowerSet.map (OrderHom.const W center) =
      ContinuousMap.const (WithLowerSet W) (WithLowerSet.toLowerSet center) := by
    ext v
    rfl
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨WithLowerSet.toLowerSet center, by
    simpa only [WithLowerSet.map_id, mapConst] using up.trans down.symm⟩

/-- In a height-one core with exactly three minima and ordinary category equal
to its maxima count, any distinct maxima have at least two shared minima. -/
theorem common_minima_pair_of_ordinaryCategory_eq_maxima
    (P : Type u) [PartialOrder P] [Fintype P] (core : NoBeat P)
    (noIsolated : ∀ x : P, ¬ (IsMin x ∧ IsMax x)) (none : middle P = ∅)
    (three : (minima P).card = 3) (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card)
    {a b : P} (ma : IsMax a) (mb : IsMax b) (different : a ≠ b) :
    ∃ x y : P, x ≠ y ∧ IsMin x ∧ IsMin y ∧ x < a ∧ x < b ∧ y < a ∧ y < b := by
  classical
  let below (z : P) := (minima P).filter (· < z)
  have many (z : P) (mz : IsMax z) : 2 ≤ (below z).card := by
    obtain ⟨x, y, ne, mx, my, xz, yz⟩ := exists_two_minima_below core (fun h => noIsolated z ⟨h, mz⟩)
    exact card_two_of_mem_distinct (Finset.mem_filter.mpr ⟨mem_minima.mpr mx, xz⟩)
      (Finset.mem_filter.mpr ⟨mem_minima.mpr my, yz⟩) ne
  let common := below a ∩ below b
  have unionBound : (below a ∪ below b).card ≤ 3 :=
    three ▸ Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have count := Finset.card_union_add_card_inter (below a) (below b)
  have positive : 0 < common.card := by
    change _ + common.card = _ at count
    have left := many a ma
    have right := many b mb
    omega
  have info {x : P} (hx : x ∈ common) : IsMin x ∧ x < a ∧ x < b := by
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
    exact ⟨mem_minima.mp (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2,
      (Finset.mem_filter.mp hb).2⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp positive
  by_cases other : ∃ y ∈ common, y ≠ x
  · obtain ⟨y, hy, ne⟩ := other
    obtain ⟨mx, xa, xb⟩ := info hx
    obtain ⟨my, ya, yb⟩ := info hy
    exact ⟨x, y, ne.symm, mx, my, xa, xb, ya, yb⟩
  · have unique (z : P) (za : z ≤ a) (zb : z ≤ b) : z = x := by
      by_contra ne
      apply other
      have aNotLeB : ¬ a ≤ b := fun h => different (h.antisymm (ma h))
      have bNotLeA : ¬ b ≤ a := fun h => different (h.antisymm (mb h)).symm
      have zal : z < a := lt_of_le_of_ne za (fun eq => aNotLeB (eq ▸ zb))
      have zbl : z < b := lt_of_le_of_ne zb (fun eq => bNotLeA (eq ▸ za))
      have min : IsMin z := by
        by_contra notMin
        have mid := mem_middle.mpr ⟨notMin, fun h => h.not_lt zal⟩
        simp [none] at mid
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_minima.mpr min, zal⟩,
        Finset.mem_filter.mpr ⟨mem_minima.mpr min, zbl⟩⟩, ne⟩
    obtain ⟨_, xa, xb⟩ := info hx
    have contracted := contractible_pair_union_of_unique_common_lower xa.le xb.le unique
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair ma mb different contracted
    have nonempty : 0 < (maxima P).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr ma⟩
    exact False.elim (ordinary.2 _ (by omega) cover)

private theorem common_minima_of_two_minima {P : Type u} [PartialOrder P] [Fintype P]
    (core : NoBeat P) (twoMin : (minima P).card = 2) {a b : P}
    (notMinA : ¬ IsMin a) (notMinB : ¬ IsMin b) :
    ∃ x y : P, x ≠ y ∧ x < a ∧ x < b ∧ y < a ∧ y < b := by
  obtain ⟨x, y, different, xMin, yMin, xa, ya⟩ := exists_two_minima_below core notMinA
  have allBelow {q : P} (qMin : IsMin q) : q < b := by
    by_contra missing
    obtain ⟨i, j, different, iMin, jMin, ib, jb⟩ := exists_two_minima_below core notMinB
    have three := card_three_of_mem_distinct (mem_minima.mpr qMin)
      (mem_minima.mpr iMin) (mem_minima.mpr jMin)
      (fun eq => missing (eq ▸ ib)) (fun eq => missing (eq ▸ jb)) different
    omega
  exact ⟨x, y, different, xa, allBelow xMin, ya, allBelow yMin⟩

private theorem exists_distinguished_minimum {P : Type u} [PartialOrder P] [Fintype P]
    (core : NoBeat P) (noIsolated : ∀ x : P, ¬ (IsMin x ∧ IsMax x))
    (three : (minima P).card = 3)
    (common : ∀ a b : P, IsMax a → IsMax b → a ≠ b →
      ∃ x y : P, x ≠ y ∧ IsMin x ∧ IsMin y ∧ x < a ∧ x < b ∧ y < a ∧ y < b) :
    ∃ t : ↥(minima P), ∀ i : ↥(minima P), i ≠ t →
      ∀ j : ↥(maxima P), i.val < j.val := by
  classical
  by_cases complete : ∀ i : ↥(minima P), ∀ j : ↥(maxima P), i.val < j.val
  · let t : ↥(minima P) := (Finset.equivFinOfCardEq three).symm (2 : Fin 3)
    exact ⟨t, fun i _ j => complete i j⟩
  simp only [not_forall] at complete
  obtain ⟨t, h, missing⟩ := complete
  refine ⟨t, fun i distinct j => ?_⟩
  have hMax := mem_maxima.mp h.property
  have jMax := mem_maxima.mp j.property
  have choose : ∃ x y : P, x ≠ y ∧ IsMin x ∧ IsMin y ∧ x < h.val ∧
      x < j.val ∧ y < h.val ∧ y < j.val := by
    by_cases same : j = h
    · subst j
      obtain ⟨x, y, xy, xmin, ymin, xh, yh⟩ :=
        exists_two_minima_below core (fun hm => noIsolated h.val ⟨hm, hMax⟩)
      exact ⟨x, y, xy, xmin, ymin, xh, xh, yh, yh⟩
    · exact common h.val j.val hMax jMax (fun e => same (Subtype.ext e.symm))
  obtain ⟨x, y, xy, xMin, yMin, xh, xj, yh, yj⟩ := choose
  have tx : t.val ≠ x := fun e => missing (e.symm ▸ xh)
  have ty : t.val ≠ y := fun e => missing (e.symm ▸ yh)
  have small : ({t.val, x, y} : Finset P) ⊆ minima P := by
    intro v belongs
    simp only [Finset.mem_insert, Finset.mem_singleton] at belongs
    rcases belongs with rfl | rfl | rfl
    · exact t.property
    · exact mem_minima.mpr xMin
    · exact mem_minima.mpr yMin
  have all : ({t.val, x, y} : Finset P) = minima P := Finset.eq_of_subset_of_card_le small
    (by rw [three]; simp [tx, ty, xy])
  have member : i.val ∈ ({t.val, x, y} : Finset P) :=
    (congrArg (fun F : Finset P => i.val ∈ F) all).mpr i.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with same | same | same
  · exact False.elim (distinct (Subtype.ext same))
  · exact same.symm ▸ xj
  · exact same.symm ▸ yj


private theorem max_label_split {B : Type u} [Finite B] (D : Set B) {d : Nat}
    (total : Nat.card B = d) :
    ∃ label : B ≃ Fin d, ∀ x : B, x ∈ D ↔ (label x).val < Nat.card D := by
  classical
  let r := Nat.card D
  let k := Nat.card (↑Dᶜ : Type u)
  let split : D ⊕ (↑Dᶜ : Type u) ≃ B := Equiv.Set.sumCompl D
  have count := Nat.card_congr split
  rw [Nat.card_sum, total] at count
  let low : D ≃ Fin r := Finite.equivFinOfCardEq rfl
  let high : (↑Dᶜ : Type u) ≃ Fin k := Finite.equivFinOfCardEq rfl
  let joined : Fin r ⊕ Fin k ≃ Fin d := finSumFinEquiv.trans (finCongr count)
  let label : B ≃ Fin d := (split.symm.trans (low.sumCongr high)).trans joined
  refine ⟨label, ?_⟩
  intro x
  obtain ⟨i | i, rfl⟩ := split.surjective x
  · have selected : split (Sum.inl i) ∈ D := i.property
    have index : (label (split (Sum.inl i))).val = (low i).val := by
      simp [label, joined]
    rw [index]
    exact iff_of_true selected (low i).isLt
  · have rejected : split (Sum.inr i) ∉ D := i.property
    have index : (label (split (Sum.inr i))).val = r + (high i).val := by
      simp [label, joined]
    rw [index]
    exact iff_of_false rejected (by omega)

private theorem extrema_equiv {P : Type u} [PartialOrder P] [Fintype P]
    (noIsolated : ∀ x : P, ¬ (IsMin x ∧ IsMax x)) (none : middle P = ∅) :
    ∃ labels : ↥(minima P) ⊕ ↥(maxima P) ≃ P,
      (∀ i : ↥(minima P), labels (Sum.inl i) = i.val) ∧
      (∀ j : ↥(maxima P), labels (Sum.inr j) = j.val) := by
  classical
  let f : ↥(minima P) ⊕ ↥(maxima P) → P := Sum.elim Subtype.val Subtype.val
  have injective : Function.Injective f := by
    rintro (a | a) (b | b) same
    · exact congrArg Sum.inl (Subtype.ext same)
    · change a.val = b.val at same
      exact False.elim (noIsolated a.val ⟨mem_minima.mp a.property,
        same.symm ▸ mem_maxima.mp b.property⟩)
    · change a.val = b.val at same
      exact False.elim (noIsolated a.val ⟨same.symm ▸ mem_minima.mp b.property,
        mem_maxima.mp a.property⟩)
    · exact congrArg Sum.inr (Subtype.ext same)
  have onto : Function.Surjective f := by
    intro x
    by_cases low : IsMin x
    · exact ⟨.inl ⟨x, mem_minima.mpr low⟩, rfl⟩
    have high : IsMax x := by
      by_contra refused
      have mid : x ∈ middle P := mem_middle.mpr ⟨low, refused⟩
      simp [none] at mid
    exact ⟨.inr ⟨x, mem_maxima.mpr high⟩, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨injective, onto⟩, fun _ => rfl, fun _ => rfl⟩

theorem noBeat_connected_ordinary_add_three_shape
    (P : Type u) [PartialOrder P] [Fintype P] (base : P)
    (connected : ∀ x, (comparabilitySetoid P).r x base) (core : NoBeat P)
    {d : Nat} (two : 2 ≤ d) (ordinary : HasOrdinaryCategory (WithLowerSet P) d)
    (size : Nat.card P = d + 3) :
    (minima P).card = 3 ∧ (maxima P).card = d ∧ middle P = ∅ := by
  classical
  letI : Nonempty P := ⟨base⟩
  have card : Fintype.card P = d+3 := by simpa only [Nat.card_eq_fintype_card] using size
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected base connected
  have manyMin := minima_card_ge_two core noIsolated
  have manyMax : d ≤ (maxima P).card := Nat.le_of_not_gt fun small =>
    ordinary.2 _ small (hasCategoricalOpenCover_maxima P)
  have total := ObstructionStructure.level_card_sum noIsolated
  have short := heightLEOne_of_noBeat_connected_ordinary_nearMinimum base connected two ordinary size.le core
  have none : middle P = ∅ := by
    by_contra nonempty
    obtain ⟨y, member⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
    obtain ⟨lo, lower⟩ := not_isMin_iff.mp (mem_middle.mp member).1
    obtain ⟨hi, upper⟩ := not_isMax_iff.mp (mem_middle.mp member).2
    exact short lower upper
  have zero := Finset.card_eq_zero.mpr none
  have threeMin : (minima P).card = 3 := by
    by_contra distinct
    have twoMin : (minima P).card = 2 := by omega
    have eqMax := ordinaryCategory_eq_maxima_of_common_lower_pairs P short
      (fun a b ma mb _ => common_minima_of_two_minima core twoMin
        (fun h => noIsolated a ⟨h, ma⟩) (fun h => noIsolated b ⟨h, mb⟩))
    have equal := ordinary.unique eqMax
    omega
  exact ⟨threeMin, by omega, none⟩

/-- The three-minimum normal form applies to the ordinary beat core
of the given size at either first-attainment depth. -/
theorem noBeat_connected_ordinary_add_three_orderIso_extremal
    (P : Type u) [PartialOrder P] [Fintype P] (base : P)
    (connected : ∀ x, (comparabilitySetoid P).r x base) (core : NoBeat P)
    {d : Nat} (two : 2 ≤ d) (ordinary : HasOrdinaryCategory (WithLowerSet P) d)
    (size : Nat.card P = d + 3) :
    ∃ r : Nat, 2 ≤ r ∧ r ≤ d ∧ Nonempty (P ≃o DepthTwoExtremalOrder d r) := by
  classical
  have size' : Fintype.card P = d + 3 := by simpa only [Nat.card_eq_fintype_card] using size
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have noIso := not_isolated_of_connected base connected
  obtain ⟨three, maxCard, none⟩ :=
    noBeat_connected_ordinary_add_three_shape P base connected core two ordinary size
  have common := fun (a b : P) ma mb ne =>
    common_minima_pair_of_ordinaryCategory_eq_maxima P core noIso none three
      (maxCard.symm ▸ ordinary) (a := a) (b := b) ma mb ne
  obtain ⟨t, universal⟩ := exists_distinguished_minimum core noIso three common
  let H := ↥(maxima P)
  let incident : Set H := {j | t.val < j.val}
  let r := Nat.card incident
  have total : Nat.card H = d :=
    Nat.card_eq_fintype_card.trans ((Fintype.card_coe (maxima P)).trans maxCard)
  have within : r ≤ d := by
    rw [← total]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨j₁, j₂, distinct, hj₁, hj₂, edge₁, edge₂⟩ :=
    exists_two_maxima_above core (fun high => noIso t.val ⟨mem_minima.mp t.property, high⟩)
  have two : 2 ≤ r := by
    let a : incident := ⟨⟨j₁, mem_maxima.mpr hj₁⟩, edge₁⟩
    let b : incident := ⟨⟨j₂, mem_maxima.mpr hj₂⟩, edge₂⟩
    have hb : a ≠ b := fun eq => distinct (congrArg (fun y : incident => y.val.val) eq)
    letI : Nontrivial incident := ⟨⟨a, b, hb⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨hi, hi_order⟩ := max_label_split incident total
  obtain ⟨part, partLow, partHigh⟩ := extrema_equiv noIso none
  let e := (Finset.equivFinOfCardEq three).symm
  let lo : Fin 3 ≃ ↥(minima P) := (Equiv.swap (2 : Fin 3) (e.symm t)).trans e
  have third : lo 2 = t := by simp [lo]
  have lo_order (i : Fin 3) (j : Fin d) :
      (lo i).val < (hi.symm j).val ↔ i.val < 2 ∨ j.val < r := by
    by_cases bottom : i = 2
    · subst i
      rw [third]
      have indexed := hi_order (hi.symm j)
      rw [hi.apply_symm_apply] at indexed
      change t.val < (hi.symm j).val ↔ j.val < r at indexed
      exact indexed.trans (by simp)
    · have small : i.val < 2 := by
        have diff : i.val ≠ 2 := fun eq => bottom (Fin.ext eq)
        omega
      exact iff_of_true (universal _ (fun eq => bottom (lo.injective (eq.trans third.symm))) _)
        (Or.inl small)
  let relabel : DepthTwoExtremalOrder d r ≃ P := (lo.sumCongr hi.symm).trans part
  have lowVal (i : Fin 3) : relabel (DepthTwoExtremalOrder.lower i) = (lo i).val := partLow _
  have highVal (j : Fin d) : relabel (DepthTwoExtremalOrder.upper j) = (hi.symm j).val := partHigh _
  have edges {x y : DepthTwoExtremalOrder d r} : relabel x < relabel y ↔ x < y := by
    rcases DepthTwoExtremalOrder.cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases DepthTwoExtremalOrder.cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [lowVal, lowVal]
      exact iff_of_false (mem_minima.mp (lo j).property).not_lt
        (fun h => by
          obtain ⟨_, k, _, upper, _⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp h
          exact DepthTwoExtremalOrder.lower_ne_upper j k upper)
    · rw [lowVal, highVal, DepthTwoExtremalOrder.lower_lt_upper]
      exact lo_order i j
    · rw [highVal, lowVal]
      exact iff_of_false (mem_maxima.mp (hi.symm i).property).not_lt
        (fun h => by
          obtain ⟨k, _, lower, _, _⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp h
          exact DepthTwoExtremalOrder.lower_ne_upper k i lower.symm)
    · rw [highVal, highVal]
      exact iff_of_false (mem_maxima.mp (hi.symm i).property).not_lt
        (fun h => by
          obtain ⟨k, _, lower, _, _⟩ := (DepthTwoExtremalOrder.lt_iff _ _).mp h
          exact DepthTwoExtremalOrder.lower_ne_upper k i lower.symm)
  exact ⟨r, two, within, ⟨(OrderIso.ofRelIsoLT ⟨relabel, edges⟩).symm⟩⟩


#print axioms noBeat_connected_ordinary_add_three_shape
#print axioms noBeat_connected_ordinary_add_three_orderIso_extremal

namespace DepthTwoExtremalOrder

variable {d r : Nat}

private def includeTwo (d r : Nat) : BipartiteTwoOrder d →o DepthTwoExtremalOrder d r where
  toFun := Sum.elim (fun i : CategoryOrder bipartiteTwoBase =>
    lower ((i : Fin 2).castLE (by decide))) upper
  monotone' := by
    intro x y h
    induction x using DiscreteMaxima.cases with
    | hb x =>
      induction y using DiscreteMaxima.cases with
      | hb y =>
        have same := (bipartiteTwoBase_discrete x y).mp ((DiscreteMaxima.base_le_base x y).mp h)
        subst y
        exact le_rfl
      | ha j => exact ((lower_lt_upper _ j).mpr (Or.inl x.isLt)).le
    | ha i =>
      induction y using DiscreteMaxima.cases with
      | hb y => exact (DiscreteMaxima.not_apex_le_base i y h).elim
      | ha j =>
        have same := (DiscreteMaxima.apex_le_apex i j).mp h
        subst j
        exact le_rfl

private def foldToTwo (d r : Nat) : DepthTwoExtremalOrder d r →o BipartiteTwoOrder d where
  toFun := Sum.elim
    (fun i : Fin 3 => DiscreteMaxima.base (if h : i.val < 2 then ⟨i.val, h⟩ else (0 : Fin 2)))
    DiscreteMaxima.apex
  monotone' := by
    intro x y h
    by_cases equal : x = y
    · subst y
      exact le_rfl
    · obtain ⟨_, _, rfl, rfl, _⟩ := (lt_iff x y).mp (lt_of_le_of_ne h equal)
      exact DiscreteMaxima.base_le_apex _ _

/-- Folding the third lower point onto the first leaves the two-lower-point
complete bipartite order as an order retract. -/
theorem bipartiteTwo_retract (d r : Nat) :
    ∃ (i : BipartiteTwoOrder d →o DepthTwoExtremalOrder d r)
      (f : DepthTwoExtremalOrder d r →o BipartiteTwoOrder d), f.comp i = OrderHom.id := by
  refine ⟨includeTwo d r, foldToTwo d r, DFunLike.ext _ _ ?_⟩
  intro x
  induction x using DiscreteMaxima.cases with
  | hb x =>
    change DiscreteMaxima.base (if h : x.val < 2 then ⟨x.val, h⟩ else (0 : Fin 2)) =
      DiscreteMaxima.base x
    rw [dif_pos x.isLt]
    exact congrArg (fun a : CategoryOrder bipartiteTwoBase =>
      (DiscreteMaxima.base a : BipartiteTwoOrder d)) (Fin.ext rfl)
  | ha _ => rfl
end DepthTwoExtremalOrder

end FiniteTopology
