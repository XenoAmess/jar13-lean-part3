module

public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleStructure
public import FiniteTopologyLSWeakDeletionHighTargetSortedLabels
public import FiniteTopologyLabeling

@[expose] public section

namespace FiniteTopology.HighTarget

private theorem fold_setBit_testBit (positions : List Nat) (acc bit : Nat) :
    (positions.foldl (fun n k => n ||| (1 <<< k)) acc).testBit bit =
      (acc.testBit bit || decide (bit ∈ positions)) := by
  induction positions generalizing acc with
  | nil => simp
  | cons p positions ih =>
    rw [List.foldl_cons, ih]
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.or_assoc, eq_comm]

private theorem pilot_mask_bound_of_zero_high {s k : Nat}
    (h : ∀ j ≥ k, s.testBit j = false) : s < 2 ^ k := by
  have equal : s = s % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases small : j < k
    · simp [Nat.testBit_mod_two_pow, small]
    · simp [Nat.testBit_mod_two_pow, small, h j (Nat.le_of_not_gt small)]
  rw [equal]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end FiniteTopology.HighTarget

/-! Explicit labels for the three feasible middle orders with two minima and
four middle points. -/

namespace FiniteTopology.HighTarget

open ObstructionStructure

universe u

/-- Pattern 0 is an antichain. Patterns 1 and 2 have two lower middle
vertices and respectively one or two upper vertices. -/
def twoFourMiddleLT (pattern : Fin 3) (i j : Fin 4) : Prop :=
  pattern.val ≠ 0 ∧ i.val < 2 ∧ (j.val = 2 ∨ pattern.val = 2 ∧ j.val = 3)

private def forkLabels
    {C : Type u} [PartialOrder C] [Fintype C] (f : FourMiddleFork C) :
    Fin 4 → middle C :=
  ![⟨f.i, mem_middle.mpr f.iMiddle⟩, ⟨f.k, mem_middle.mpr f.kMiddle⟩,
    ⟨f.j, mem_middle.mpr f.jMiddle⟩, ⟨f.l, mem_middle.mpr f.lMiddle⟩]

private theorem forkLabels_bijective
    {C : Type u} [PartialOrder C] [Fintype C] (f : FourMiddleFork C) :
    Function.Bijective (forkLabels f) := by
  classical
  constructor
  · intro i j e
    have value := congrArg Subtype.val e
    fin_cases i <;> fin_cases j <;>
      simp_all [forkLabels, f.ik, f.ij, f.il, f.kj, f.kl, f.jl,
        Ne.symm f.ik, Ne.symm f.ij, Ne.symm f.il, Ne.symm f.kj, Ne.symm f.kl, Ne.symm f.jl]
  · intro x
    rcases f.allMiddle (mem_middle.mp x.property) with h | h | h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
    · exact ⟨2, Subtype.ext h.symm⟩
    · exact ⟨3, Subtype.ext h.symm⟩

/-- Analytic classification gives a concrete, increasing middle labelling. -/
theorem exists_twoFourMiddleLabel
    {C : Type u} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (mins : (minima C).card ≤ 2) (mids : (middle C).card = 4) :
    ∃ pattern : Fin 3, ∃ e : middle C ≃ Fin 4,
      ∀ i j : middle C, i < j ↔ twoFourMiddleLT pattern (e i) (e j) := by
  classical
  rcases two_minima_four_middle_shape core mins mids.le with anti | fork
  · let e := Fintype.equivFinOfCardEq ((Fintype.card_coe (middle C)).trans mids)
    refine ⟨0, e, fun i j => ?_⟩
    change i.val < j.val ↔ _
    simp [twoFourMiddleLT, anti (mem_middle.mp i.property) (mem_middle.mp j.property)]
  · obtain ⟨f⟩ := fork
    let e : Fin 4 ≃ middle C := Equiv.ofBijective (forkLabels f) (forkLabels_bijective f)
    let pattern : Fin 3 := if f.i < f.l then 2 else 1
    refine ⟨pattern, e.symm, ?_⟩
    intro i j
    have h := f.strict (mem_middle.mp i.property) (mem_middle.mp j.property)
    change i.val < j.val ↔ _
    rw [h]
    generalize eqi : e.symm i = a
    generalize eqj : e.symm j = b
    have first : i.val = ((forkLabels f) a).val := by
      have eq := congrArg e eqi
      simpa [e] using (congrArg Subtype.val eq)
    have last : j.val = ((forkLabels f) b).val := by
      have eq := congrArg e eqj
      simpa [e] using (congrArg Subtype.val eq)
    rw [first, last]
    fin_cases a <;> fin_cases b <;>
      by_cases il : f.i < f.l <;>
      simp [twoFourMiddleLT, pattern, il, forkLabels,
        f.ik, f.ij, f.il, f.kj, f.kl, f.jl, Ne.symm f.ik, Ne.symm f.ij,
        Ne.symm f.il, Ne.symm f.kj, Ne.symm f.kl, Ne.symm f.jl]

#print axioms exists_twoFourMiddleLabel

end FiniteTopology.HighTarget

/-! Layer-respecting labels and strict encodings for a tight survivor. -/

namespace FiniteTopology

open Set ObstructionStructure

universe u

/-- The first two labels are minima, the next four are middle points,
and the remaining b labels are maxima. -/
structure TwoFourLayerLabel (C : Type u) [PartialOrder C] (b : Nat) where
  vertices : C ≃ Fin (6 + b)
  min_iff : ∀ x, IsMin x ↔ (vertices x).val < 2
  middle_iff : ∀ x, IsMiddle x ↔ 2 ≤ (vertices x).val ∧ (vertices x).val < 6
  max_iff : ∀ x, IsMax x ↔ 6 ≤ (vertices x).val


/-- An order with the three proposed layer counts has a layer-preserving
labelling whenever no point is both minimal and maximal. -/
theorem exists_twoFourLayerLabel
    (C : Type u) [PartialOrder C] [Fintype C] (b : Nat)
    (low : minima C ≃ Fin 2) (central : middle C ≃ Fin 4) (high : maxima C ≃ Fin b)
    (notIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x)) :
    ∃ labels : TwoFourLayerLabel C b,
      (∀ x : minima C, (labels.vertices x.val).val = (low x).val) ∧
      (∀ x : middle C, (labels.vertices x.val).val = (central x).val + 2) ∧
      (∀ x : maxima C, (labels.vertices x.val).val = (high x).val + 6) := by
  classical
  let B := minima C
  let M := middle C
  let T := maxima C
  let locate (x : C) : (B ⊕ M) ⊕ T :=
    if bm : IsMin x then .inl (.inl ⟨x, mem_minima.mpr bm⟩)
    else if tm : IsMax x then .inr ⟨x, mem_maxima.mpr tm⟩
    else .inl (.inr ⟨x, mem_middle.mpr ⟨bm, tm⟩⟩)
  let recover : (B ⊕ M) ⊕ T → C :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  let partition : C ≃ (B ⊕ M) ⊕ T := {
    toFun := locate
    invFun := recover
    left_inv := by
      intro x
      by_cases bm : IsMin x
      · simp [locate, recover, bm]
      · by_cases tm : IsMax x <;> simp [locate, recover, bm, tm]
    right_inv := by
      rintro ((x | x) | x)
      · have min : IsMin x.val := mem_minima.mp x.property
        simp [locate, recover, min]
      · obtain ⟨notMin, notMax⟩ := mem_middle.mp x.property
        simp [locate, recover, notMin, notMax]
      · have max : IsMax x.val := mem_maxima.mp x.property
        have notMin : ¬ IsMin x.val := fun min => notIsolated x.val ⟨min, max⟩
        simp [locate, recover, notMin, max]
  }
  let mergeLower : B ⊕ M ≃ Fin 6 := (Equiv.sumCongr low central).trans finSumFinEquiv
  let labels : C ≃ Fin (6 + b) := partition.trans ((Equiv.sumCongr mergeLower high).trans finSumFinEquiv)
  have minValue {x : C} (min : IsMin x) :
      (labels x).val = (low ⟨x, mem_minima.mpr min⟩).val := by
    simp [labels, partition, locate, mergeLower, min, finSumFinEquiv, Equiv.sumCongr, Sum.map, Nat.add_comm]
  have minRange {x : C} (min : IsMin x) : (labels x).val < 2 := by
    rw [minValue min]
    exact (low ⟨x, mem_minima.mpr min⟩).isLt
  have midValue {x : C} (mid : IsMiddle x) :
      (labels x).val = (central ⟨x, mem_middle.mpr mid⟩).val + 2 := by
    simp [labels, partition, locate, mergeLower, mid.1, mid.2, finSumFinEquiv, Equiv.sumCongr, Sum.map, Nat.add_comm]
  have maxValue {x : C} (max : IsMax x) :
      (labels x).val = (high ⟨x, mem_maxima.mpr max⟩).val + 6 := by
    have noMin : ¬ IsMin x := fun min => notIsolated x ⟨min, max⟩
    simp [labels, partition, locate, noMin, max, finSumFinEquiv, Equiv.sumCongr, Sum.map, Nat.add_comm]
  have midRange {x : C} (mid : IsMiddle x) : 2 ≤ (labels x).val ∧ (labels x).val < 6 := by
    rw [midValue mid]
    have small := (central ⟨x, mem_middle.mpr mid⟩).isLt
    omega
  have maxRange {x : C} (max : IsMax x) : 6 ≤ (labels x).val := by
    rw [maxValue max]
    omega
  refine ⟨⟨labels, fun x => ⟨minRange, ?_⟩, fun x => ⟨midRange, ?_⟩, fun x => ⟨maxRange, ?_⟩⟩, ?_⟩
  · intro range
    by_cases min : IsMin x
    · exact min
    · by_cases max : IsMax x
      · have large := maxRange max
        omega
      · have large := (midRange ⟨min, max⟩).1
        omega
  · intro range
    have notMin : ¬ IsMin x := by
      intro min
      have small := minRange min
      omega
    have notMax : ¬ IsMax x := by
      intro max
      have large := maxRange max
      omega
    exact ⟨notMin, notMax⟩
  · intro range
    by_cases max : IsMax x
    · exact max
    · by_cases min : IsMin x
      · have small := minRange min
        omega
      · have small := (midRange ⟨min, max⟩).2
        omega

  · exact ⟨fun x => minValue (mem_minima.mp x.property),
      fun x => midValue (mem_middle.mp x.property),
      fun x => maxValue (mem_maxima.mp x.property)⟩

#print axioms exists_twoFourLayerLabel

end FiniteTopology

/-! Executable row encoding for the two-minimum, four-middle pilot. -/

namespace FiniteTopology.HighTarget

/-- The six lower labels are two common minimum points and a classified
four-point middle order. -/
def pilotLowerStrict (pattern : Fin 3) (a b : Nat) : Bool :=
  decide (a < 2 ∧ 2 ≤ b ∧ b < 6) ||
  decide (pattern.val ≠ 0 ∧ 2 ≤ a ∧ a < 4 ∧
    (b = 4 ∨ pattern.val = 2 ∧ b = 5))

/-- The strict order on eleven labels, given the five maximal supports. -/
def pilotStrict (pattern : Fin 3) (caps : List Nat) (a b : Nat) : Bool :=
  if b < 6 then pilotLowerStrict pattern a b else
    decide (a < 6) && caps[b - 6]!.testBit a

/-- A possible maximal support is a nonempty downset below the maximal
layer and has no greatest point. -/
def pilotTypeCheck (pattern : Fin 3) (t : Nat) : Bool :=
  (t != 0) &&
  (List.range 6).all (fun z =>
    !t.testBit z || ((List.range 6).all (fun q => !pilotLowerStrict pattern q z || t.testBit q) &&
      (List.range 6).any (fun q => t.testBit q && q != z && !pilotLowerStrict pattern q z)))

def pilotTypes (pattern : Fin 3) : List Nat :=
  (List.range 64).filter (pilotTypeCheck pattern)

def pilotRows (pattern : Fin 3) (caps : List Nat) : Rows :=
  List.ofFn fun i : Fin 11 =>
    ((List.range 11).filter (pilotStrict pattern caps i.val)).foldl
      (fun acc j => acc ||| (1 <<< j)) 0

theorem pilotRows_length (pattern : Fin 3) (caps : List Nat) :
    (pilotRows pattern caps).length = 11 := by
  simp [pilotRows]

theorem pilotRows_strict (pattern : Fin 3) (caps : List Nat) (i j : Fin 11) :
    strict (pilotRows pattern caps) i j = pilotStrict pattern caps i.val j.val := by
  unfold strict pilotRows
  rw [List.getElem?_eq_getElem (by simpa using i.isLt), Option.getD_some, List.getElem_ofFn]
  rw [fold_setBit_testBit]
  simp [List.mem_filter, List.mem_range, j.isLt]

def pilotCapsFrom (types : List Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, lo =>
    types.flatMap fun a =>
      if lo ≤ a then (pilotCapsFrom types n a).map (List.cons a) else []

theorem mem_pilotCapsFrom {types caps : List Nat} {lo : Nat}
    (admissible : ∀ c ∈ caps, c ∈ types)
    (ordered : caps.Pairwise (· ≤ ·))
    (bounded : ∀ c ∈ caps, lo ≤ c) :
    caps ∈ pilotCapsFrom types caps.length lo := by
  induction caps generalizing lo with
  | nil => simp [pilotCapsFrom]
  | cons first tail ih =>
    have h := List.pairwise_cons.mp ordered
    have firstType := admissible first (List.mem_cons_self ..)
    have follows := bounded first (List.mem_cons_self ..)
    have remaining := ih (lo := first)
      (fun c hc => admissible c (List.mem_cons_of_mem _ hc)) h.2 h.1
    rw [List.length_cons, pilotCapsFrom, List.mem_flatMap]
    exact ⟨first, firstType, by simpa [follows] using List.mem_map_of_mem (f := List.cons first) remaining⟩

#print axioms pilotRows_strict
#print axioms mem_pilotCapsFrom

end FiniteTopology.HighTarget

namespace FiniteTopology.HighTarget

def pilotLayerCheck (rows : Rows) : Bool :=
  (List.range 6).all fun i => (List.range 11).any fun j => strict rows i j

def pilotRosterEligible (rows : Rows) : Bool :=
  orderCheck 11 rows && noBeatCheck 11 rows && pilotLayerCheck rows

end FiniteTopology.HighTarget

/-! Strict comparisons and numerical support masks of the labelled geometry. -/

namespace FiniteTopology.HighTarget

open ObstructionStructure

universe u

section Lower

variable {C : Type u} [PartialOrder C] [Fintype C]
variable (bottom : minima C ≃ Fin 2) (centre : middle C ≃ Fin 4)

/-- The two bottom labels followed by the four middle labels. -/
def pilotLowerVertex (i : Fin 6) : C :=
  if h : i.val < 2 then (bottom.symm ⟨i, h⟩).val
  else (centre.symm ⟨i.val - 2, by omega⟩).val

theorem pilotLowerVertex_middle {i : Fin 6} (mid : 2 ≤ i.val) :
    IsMiddle (pilotLowerVertex bottom centre i) := by
  simp only [pilotLowerVertex, dif_neg (Nat.not_lt.mpr mid)]
  exact mem_middle.mp (centre.symm _).property

theorem pilotLowerVertex_min {i : Fin 6} (min : i.val < 2) :
    IsMin (pilotLowerVertex bottom centre i) := by
  simp only [pilotLowerVertex, dif_pos min]
  exact mem_minima.mp (bottom.symm _).property

theorem pilotLowerVertex_comparison (core : NoBeat C) (minimaSmall : (minima C).card ≤ 2)
    {pattern : Fin 3}
    (middleOrder : ∀ i j : middle C, i < j ↔ twoFourMiddleLT pattern (centre i) (centre j))
    (i j : Fin 6) :
    pilotLowerStrict pattern i j = true ↔ pilotLowerVertex bottom centre i < pilotLowerVertex bottom centre j := by
  simp only [pilotLowerStrict, Bool.or_eq_true, decide_eq_true_eq]
  by_cases jMin : j.val < 2
  · have jMinimum := pilotLowerVertex_min bottom centre jMin
    constructor
    · omega
    · exact fun h => (jMinimum.not_lt h).elim
  · have jMiddle := pilotLowerVertex_middle bottom centre (Nat.le_of_not_gt jMin)
    by_cases iMin : i.val < 2
    · have iMinimum := pilotLowerVertex_min bottom centre iMin
      have shown := every_minimum_below_of_two_minima core minimaSmall iMinimum jMiddle.1
      exact ⟨fun _ => shown, fun _ => Or.inl ⟨iMin, Nat.le_of_not_gt jMin, j.isLt⟩⟩
    · have iRange : i.val - 2 < 4 := by omega
      have jRange : j.val - 2 < 4 := by omega
      simp only [pilotLowerVertex, dif_neg iMin, dif_neg jMin]
      let i' : Fin 4 := ⟨i.val - 2, iRange⟩
      let j' : Fin 4 := ⟨j.val - 2, jRange⟩
      change _ ↔ centre.symm i' < centre.symm j'
      rw [middleOrder, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [twoFourMiddleLT, i', j']
      omega

/-- A maximum is represented by the bitset of its lower-layer predecessors. -/
noncomputable def pilotSupport (x : C) : Nat := by
  classical
  exact ((List.finRange 6).filter (fun i => decide (pilotLowerVertex bottom centre i < x))).foldl
    (fun acc i => acc ||| (1 <<< i.val)) 0

theorem pilotSupport_lt (x : C) : pilotSupport bottom centre x < 64 := by
  classical
  unfold pilotSupport
  change _ < 2^6
  apply pilot_mask_bound_of_zero_high
  intro k high
  have folded : ∀ (l : List (Fin 6)) (start : Nat),
      l.foldl (fun acc i => acc ||| (1 <<< i.val)) start =
        (l.map Fin.val).foldl (fun acc i => acc ||| (1 <<< i)) start := by
    intro l start
    rw [List.foldl_map]
  rw [folded, fold_setBit_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply decide_eq_false
  rintro hm
  obtain ⟨j, _, e⟩ := List.mem_map.mp hm
  exact (Nat.not_lt.mpr high (e ▸ j.isLt))

theorem pilotSupport_bit (x : C) (i : Fin 6) :
    (pilotSupport bottom centre x).testBit i.val = true ↔ pilotLowerVertex bottom centre i < x := by
  classical
  unfold pilotSupport
  have folded (xs : List (Fin 6)) :
      xs.foldl (fun acc j => acc ||| (1 <<< j.val)) 0 =
        (xs.map Fin.val).foldl (fun acc j => acc ||| (1 <<< j)) 0 := by
    rw [List.foldl_map]
  rw [folded, fold_setBit_testBit]
  constructor
  · intro checked
    simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at checked
    obtain ⟨j, own, same⟩ := List.mem_map.mp checked
    have equal : j = i := Fin.ext same
    have present : decide (pilotLowerVertex bottom centre j < x) = true :=
      (List.mem_filter.mp own).2
    exact equal ▸ of_decide_eq_true present
  · intro depends
    simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq]
    exact List.mem_map.mpr ⟨i, by simp [List.mem_filter, depends], rfl⟩

theorem pilotLowerVertex_has_label {b : Nat}
    (labels : TwoFourLayerLabel C b)
    (lowSpec : ∀ x : minima C, (labels.vertices x.val).val = (bottom x).val)
    (midSpec : ∀ x : middle C, (labels.vertices x.val).val = (centre x).val + 2)
    (i : Fin 6) : (labels.vertices (pilotLowerVertex bottom centre i)).val = i.val := by
  by_cases h : i.val < 2
  · simp only [pilotLowerVertex, dif_pos h]
    erw [lowSpec]
    simp
  · simp only [pilotLowerVertex, dif_neg h]
    erw [midSpec]
    simp only [Equiv.apply_symm_apply]
    omega

end Lower

#print axioms pilotLowerVertex_comparison
#print axioms pilotSupport_bit
#print axioms pilotSupport_lt

end FiniteTopology.HighTarget

/-! The external layer data used for the eleven-point target pilot is
extracted from any abstract order with the requisite layers. -/

namespace FiniteTopology.HighTarget

open ObstructionStructure Topology

universe u v

/-- Any connected beat-free order with the two/four/five layers is
isomorphic to an eligible sorted support row. -/
theorem exists_pilot_encoding {C : Type v} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = 2) (mids : (middle C).card = 4)
    (maxs : (maxima C).card = 5) (noIsolated : ∀ p : C, ¬ (IsMin p ∧ IsMax p)) :
    ∃ pattern : Fin 3, ∃ caps : List Nat,
      caps.length = 5 ∧ caps.Pairwise (· ≤ ·) ∧
      (∀ t ∈ caps, t ∈ pilotTypes pattern) ∧
      pilotRosterEligible (pilotRows pattern caps) = true ∧
      (∀ order : StrictOrder 11 (pilotRows pattern caps), Nonempty (CategoryOrder order ≃o C)) := by
  classical
  let low : minima C ≃ Fin 2 := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans mins)
  obtain ⟨pattern, centre, middleOrder⟩ := exists_twoFourMiddleLabel core mins.le mids
  let key (x : maxima C) : Nat := pilotSupport low centre x.val
  obtain ⟨high, monotone⟩ := exists_nat_sorted_labels key ((Fintype.card_coe _).trans maxs)
  obtain ⟨label, lowSpec, midSpec, highSpec⟩ := exists_twoFourLayerLabel C 5 low centre high noIsolated
  let top (j : Fin 5) : C := (high.symm j).val
  let caps : List Nat := List.ofFn (fun j : Fin 5 => key (high.symm j))
  let below := pilotLowerVertex low centre
  have lowerLabel (i : Fin 6) : (label.vertices (below i)).val = i.val :=
    pilotLowerVertex_has_label low centre label lowSpec midSpec i
  have lowerBack (i : Fin 11) (bound : i.val < 6) : label.vertices.symm i = below ⟨i.val, bound⟩ := by
    apply label.vertices.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (lowerLabel (⟨i.val, bound⟩ : Fin 6)).symm
  have upperBack (j : Fin 11) (bound : 6 ≤ j.val) :
      label.vertices.symm j = top ⟨j.val - 6, by omega⟩ := by
    apply label.vertices.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have val := highSpec (high.symm ⟨j.val - 6, by omega⟩)
    simp only [Equiv.apply_symm_apply] at val
    change j.val = (label.vertices (high.symm _).val).val
    omega
  have supportNotEmpty (v : maxima C) : key v ≠ 0 := by
    intro zero
    have nonmin : ¬ IsMin v.val := fun hv => noIsolated v.val ⟨hv, mem_maxima.mp v.property⟩
    have min := pilotLowerVertex_min low centre (i := (0 : Fin 6)) (by decide)
    have le := every_minimum_below_of_two_minima core mins.le min nonmin
    have atZero := (pilotSupport_bit low centre v.val (0 : Fin 6)).mpr le
    change (key v).testBit 0 = true at atZero
    simp [zero] at atZero
  have lowCompare (i j : Fin 6) :
      pilotLowerStrict pattern i j = true ↔ below i < below j :=
    pilotLowerVertex_comparison low centre core mins.le middleOrder i j
  have kind (v : maxima C) : key v ∈ pilotTypes pattern := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (pilotSupport_lt low centre v.val), ?_⟩
    unfold pilotTypeCheck
    refine Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (supportNotEmpty v), ?_⟩
    apply List.all_eq_true.mpr
    intro z range
    let Z : Fin 6 := ⟨z, List.mem_range.mp range⟩
    by_cases bit : (key v).testBit z = true
    · simp only [bit, Bool.not_true, Bool.false_or]
      have zv : below Z < v.val := (pilotSupport_bit low centre v.val Z).mp bit
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · apply List.all_eq_true.mpr
        intro y rangeY
        let Y : Fin 6 := ⟨y, List.mem_range.mp rangeY⟩
        by_cases branch : pilotLowerStrict pattern y z = true
        · have yz := (lowCompare Y Z).mp branch
          have inside := (pilotSupport_bit low centre v.val Y).mpr (yz.trans zv)
          simp [branch, show (key v).testBit y = true from inside]
        · simp [Bool.eq_false_iff.mpr branch]
      · have existsOther : ∃ y : C, y < v.val ∧ ¬ y ≤ below Z := by
          by_contra! noWitness
          exact (core v.val).2 ⟨below Z, zv, noWitness⟩
        obtain ⟨y, yv, notBelow⟩ := existsOther
        have noMax : ¬ IsMax y := fun max => max.not_lt yv
        have rangeY : (label.vertices y).val < 6 :=
          Nat.lt_of_not_ge fun ge => noMax ((label.max_iff y).mpr ge)
        let Y : Fin 6 := ⟨(label.vertices y).val, rangeY⟩
        have identify : below Y = y := by
          symm
          simpa only [Equiv.symm_apply_apply] using lowerBack (label.vertices y) rangeY
        have yneq : Y.val ≠ z := by
          intro equal
          have eq : Y = Z := Fin.ext equal
          exact notBelow (by rw [← identify, eq])
        have noLT : pilotLowerStrict pattern Y Z = false :=
          Bool.eq_false_iff.mpr fun yes => notBelow (by simpa only [identify] using ((lowCompare Y Z).mp yes).le)
        have comparison : below Y < v.val := by rwa [identify]
        have point : (key v).testBit Y.val = true :=
          (pilotSupport_bit low centre v.val Y).mpr comparison
        have noLTAt : pilotLowerStrict pattern Y.val z = false := noLT
        apply List.any_eq_true.mpr
        exact ⟨Y.val, List.mem_range.mpr Y.isLt, by simp [point, yneq, noLTAt]⟩
    · simp [Bool.eq_false_iff.mpr bit]
  have spec (i j : Fin 11) :
      strict (pilotRows pattern caps) i j = true ↔ label.vertices.symm i < label.vertices.symm j := by
    rw [pilotRows_strict]
    unfold pilotStrict
    by_cases jLow : j.val < 6
    · rw [if_pos jLow, lowerBack j jLow]
      by_cases iLow : i.val < 6
      · rw [lowerBack i iLow]
        exact lowCompare ⟨i.val, iLow⟩ ⟨j.val, jLow⟩
      · have maximum : IsMax (label.vertices.symm i) := (label.max_iff _).mpr
          (by simpa only [Equiv.apply_symm_apply] using Nat.le_of_not_gt iLow)
        simp only [pilotLowerStrict, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · omega
        · exact fun h => (maximum.not_lt h).elim
    · let J : Fin 5 := ⟨j.val - 6, by omega⟩
      rw [if_neg jLow, upperBack j (Nat.le_of_not_gt jLow)]
      by_cases iLow : i.val < 6
      · rw [lowerBack i iLow]
        have value : caps[j.val - 6]! = key (high.symm J) := by
          have inList : j.val - 6 < caps.length := by simp [caps]; omega
          rw [getElem!_pos caps (j.val - 6) inList]
          simp only [caps, List.getElem_ofFn, J]
        simpa only [iLow, decide_true, Bool.true_and, value] using
          pilotSupport_bit low centre (top J) (⟨i.val, iLow⟩ : Fin 6)
      · have maximum : IsMax (label.vertices.symm i) := (label.max_iff _).mpr
          (by simpa only [Equiv.apply_symm_apply] using Nat.le_of_not_gt iLow)
        simp [iLow] <;> exact maximum.not_lt
  let rows := pilotRows pattern caps
  have orderGood : orderCheck 11 rows = true := by
    unfold orderCheck
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · apply List.all_eq_true.mpr
      intro i range
      let I : Fin 11 := ⟨i, List.mem_range.mp range⟩
      have noLoop : strict rows i i = false :=
        Bool.eq_false_iff.mpr fun t => (lt_irrefl (label.vertices.symm I)) ((spec I I).mp t)
      change (!strict rows i i) = true
      simp [noLoop]
    · apply List.all_eq_true.mpr
      intro i hi
      apply List.all_eq_true.mpr
      intro j hj
      apply List.all_eq_true.mpr
      intro k hk
      let I : Fin 11 := ⟨i, List.mem_range.mp hi⟩
      let J : Fin 11 := ⟨j, List.mem_range.mp hj⟩
      let K : Fin 11 := ⟨k, List.mem_range.mp hk⟩
      by_cases ab : strict rows i j = true <;> by_cases bc : strict rows j k = true
      · have ac := (spec I J).mp ab |>.trans ((spec J K).mp bc)
        simp [ab, bc, show strict rows i k = true from (spec I K).mpr ac]
      · simp [Bool.eq_false_iff.mpr bc]
      · simp [Bool.eq_false_iff.mpr ab]
      · simp [Bool.eq_false_iff.mpr ab]
  have noBeatGood : noBeatCheck 11 rows = true := by
    apply List.all_eq_true.mpr
    intro i hi
    let I : Fin 11 := ⟨i, List.mem_range.mp hi⟩
    exact noBeatAt_complete label.vertices.symm rows spec I (core (label.vertices.symm I))
  have layersGood : pilotLayerCheck rows = true := by
    apply List.all_eq_true.mpr
    intro i hi
    let I : Fin 11 := ⟨i, (List.mem_range.mp hi).trans (by decide)⟩
    have notMax : ¬ IsMax (label.vertices.symm I) := fun max =>
      (Nat.not_lt.mpr (by simpa only [Equiv.apply_symm_apply] using
        (label.max_iff _).mp max)) (List.mem_range.mp hi)
    obtain ⟨t, lt⟩ := not_isMax_iff.mp notMax
    exact List.any_eq_true.mpr ⟨(label.vertices t).val, List.mem_range.mpr (label.vertices t).isLt,
      (spec I (label.vertices t)).mpr (by simpa only [Equiv.symm_apply_apply] using lt)⟩
  refine ⟨pattern, caps, by simp [caps], ?_, ?_, ?_, ?_⟩
  · apply List.pairwise_ofFn.mpr
    intro a b less
    exact monotone less.le
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact kind (high.symm j)
  · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨orderGood, noBeatGood⟩, layersGood⟩
  · intro order
    refine ⟨⟨label.vertices.symm, ?_⟩⟩
    intro a b
    let A : Fin 11 := a
    let B : Fin 11 := b
    change label.vertices.symm A ≤ label.vertices.symm B ↔ A = B ∨ strict rows A B = true
    rw [spec, le_iff_eq_or_lt, label.vertices.symm.apply_eq_iff_eq]

#print axioms exists_pilot_encoding

end FiniteTopology.HighTarget
