module

public import FiniteTopologyTwelveSixFourCoveredPrefix
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSFirstSubdivisionBeatCover
public import FiniteTopologyGreedyWeakCheck

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat R490FloorChecks

private def low (i : Fin 6) : Fin 12 := finSumFinEquiv (Sum.inl i : Fin 6 ⊕ Fin 6)
def tip (i : Fin 6) : Fin 12 := finSumFinEquiv (Sum.inr i : Fin 6 ⊕ Fin 6)

private def label (e : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 12) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 6)) e).trans finSumFinEquiv)

private theorem label_low (e : Equiv.Perm (Fin 6)) (i : Fin 6) :
    label e (low i) = low i := by simp [label, low, Equiv.sumCongr_apply]

private theorem label_tip (e : Equiv.Perm (Fin 6)) (i : Fin 6) :
    label e (tip i) = tip (e i) := by simp [label, tip, Equiv.sumCongr_apply]

private theorem tip_injective : Function.Injective tip :=
  fun _ _ same => Sum.inr.inj (finSumFinEquiv.injective same)

private theorem labels_for_tips (i j : Fin 6) (different : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 6), e 0 = i ∧ e 1 = j := by
  classical
  let first := Equiv.swap (0 : Fin 6) i
  let other := first 1
  have pivot : first 0 = i := by simp [first]
  have away : i ≠ other := fun same =>
    (by decide : (0 : Fin 6) ≠ 1) (first.injective (pivot.trans same))
  let next := Equiv.swap other j
  refine ⟨first.trans next, ?_, ?_⟩
  · change next (first 0) = i
    rw [pivot]
    exact Equiv.swap_apply_of_ne_of_ne away different
  · change next other = j
    simp [next]

private theorem low_col (base top : Rows) (size : base.length = 6) (i : Fin 6) :
    ((base ++ top)[(low i).val]?.getD 0) = (base[i.val]?.getD 0) := by
  change ((base ++ top)[i.val]?.getD 0) = _
  rw [List.getElem?_append_left (by omega : i.val < base.length)]

private theorem tip_col (base top : Rows) (size : base.length = 6) (i : Fin 6) :
    ((base ++ top)[(tip i).val]?.getD 0) = (top[i.val]?.getD 0) := by
  change ((base ++ top)[6+i.val]?.getD 0) = _
  rw [List.getElem?_append_right (by omega : base.length ≤ 6+i.val)]
  rw [show 6+i.val-base.length = i.val by omega]

private theorem no_tip_edge {cols : Rows} (small : ∀ x ∈ cols, x < 64)
    (i : Fin 6) (y : Fin 12) : strict (rowsFromLower 12 cols) (tip i).val y.val = false := by
  rw [strict_rowsFromLower]
  apply Nat.testBit_lt_two_pow
  have bound : cols[y.val]?.getD 0 < 64 := by
    cases col : cols[y.val]? with
    | none => simp [col]
    | some v => simpa [col] using small v (List.mem_of_getElem? col)
  change cols[y.val]?.getD 0 < 2^(6+i.val)
  exact lt_of_lt_of_le bound (by
    rw [Nat.pow_add]
    change 64 ≤ 64 * 2^i.val
    have positive : 0 < 2^i.val := Nat.pow_pos (by decide)
    omega)

private theorem tip_maximal {cols : Rows} (small : ∀ x ∈ cols, x < 64)
    (ord : StrictOrder 12 (rowsFromLower 12 cols)) (i : Fin 6) :
    IsMax (show CategoryOrder ord from tip i) := by
  apply (noSuccessor_iff ord (show CategoryOrder ord from tip i)).mp
  apply List.all_eq_true.mpr
  intro y _
  simp only [no_tip_edge small, Bool.not_false]

/-- The other four maxima never belong to the two selected principal ideals.
Their columns may therefore be omitted when checking the contraction witness. -/
def pairTemplateRows (base : Rows) (x y : Nat) : Rows :=
  rowsFromLower 12 (base ++ [x, y])

private def pairPoints (q : Fin 12) : Prop := (∃ i, q = low i) ∨ q = tip 0 ∨ q = tip 1

def pairTemplateCheck (base : Rows) (x y : Nat) : Bool :=
  let rows := pairTemplateRows base x y
  let lower := lowerMasks 12 rows
  maskedGreedy (upperMasks 12 rows) lower 12 (pairMask lower (tip 0) (tip 1))

private theorem template_agrees {base top : Rows} {x y : Nat} (size : base.length = 6)
    (modelSmall : ∀ v ∈ base ++ [x,y], v < 64) (actualSmall : ∀ v ∈ base ++ top, v < 64)
    (e : Equiv.Perm (Fin 6)) (leftMask : top[(e 0).val]?.getD 0 = x)
    (rightMask : top[(e 1).val]?.getD 0 = y) (p q : Fin 12) (selected : pairPoints q) :
      strict (pairTemplateRows base x y) p.val q.val =
      strict (rowsFromLower 12 (base ++ top)) (label e p).val (label e q).val := by
  obtain ⟨index,rfl⟩ := (finSumFinEquiv : (Fin 6 ⊕ Fin 6) ≃ Fin 12).surjective p
  rcases index with i | i
  · change strict (rowsFromLower 12 (base ++ [x,y])) (low i).val q.val =
      strict (rowsFromLower 12 (base ++ top)) (label e (low i)).val (label e q).val
    rw [label_low, strict_rowsFromLower, strict_rowsFromLower]
    rcases selected with ⟨j,rfl⟩ | rfl | rfl
    · rw [label_low, low_col _ _ size, low_col _ _ size]
    · rw [label_tip, tip_col _ _ size, tip_col _ _ size, leftMask] <;> rfl
    · rw [label_tip, tip_col _ _ size, tip_col _ _ size, rightMask] <;> rfl
  · change strict (rowsFromLower 12 (base ++ [x,y])) (tip i).val q.val =
      strict (rowsFromLower 12 (base ++ top)) (label e (tip i)).val (label e q).val
    rw [label_tip, no_tip_edge modelSmall, no_tip_edge actualSmall]

private theorem template_destination {base : Rows} {x y : Nat} (size : base.length = 6)
    (p q : Fin 12) (edge : strict (pairTemplateRows base x y) p.val q.val = true) :
    pairPoints q := by
  obtain ⟨index,rfl⟩ := (finSumFinEquiv : (Fin 6 ⊕ Fin 6) ≃ Fin 12).surjective q
  rcases index with i | i
  · exact Or.inl ⟨i,rfl⟩
  · by_cases first : i = 0
    · exact Or.inr (Or.inl (congrArg tip first))
    · by_cases second : i = 1
      · exact Or.inr (Or.inr (congrArg tip second))
      · have below : 2 ≤ i.val := by
          have ne0 : i.val ≠ 0 := fun same => first (Fin.ext same)
          have ne1 : i.val ≠ 1 := fun same => second (Fin.ext same)
          omega
        change strict (rowsFromLower 12 (base ++ [x,y])) p.val (tip i).val = true at edge
        rw [strict_rowsFromLower, tip_col _ _ size] at edge
        have missing : [x,y][i.val]? = none := List.getElem?_eq_none (by simpa using below)
        simp [missing] at edge

private theorem template_is_order {base top : Rows} {x y : Nat} (size : base.length = 6)
    (modelSmall : ∀ v ∈ base ++ [x,y], v < 64) (actualSmall : ∀ v ∈ base ++ top, v < 64)
    (actual : StrictOrder 12 (rowsFromLower 12 (base ++ top))) (e : Equiv.Perm (Fin 6))
    (leftMask : top[(e 0).val]?.getD 0 = x) (rightMask : top[(e 1).val]?.getD 0 = y) :
    StrictOrder 12 (pairTemplateRows base x y) := by
  have matched := template_agrees size modelSmall actualSmall e leftMask rightMask
  constructor
  · intro i
    apply Bool.eq_false_iff.mpr
    intro edge
    rw [matched i i (template_destination size i i edge), actual.irrefl] at edge
    contradiction
  · intro i j k step next
    have jKeep := template_destination size i j step
    have kKeep := template_destination size j k next
    rw [matched i j jKeep] at step
    rw [matched j k kKeep] at next
    exact (matched i k kKeep).trans (actual.trans _ _ _ step next)

private theorem template_order_iso {base top : Rows} {x y : Nat} (size : base.length = 6)
    (modelSmall : ∀ v ∈ base ++ [x, y], v < 64) (actualSmall : ∀ v ∈ base ++ top, v < 64)
    (model : StrictOrder 12 (pairTemplateRows base x y))
    (actual : StrictOrder 12 (rowsFromLower 12 (base ++ top))) (e : Equiv.Perm (Fin 6))
    (leftMask : top[(e 0).val]?.getD 0 = x) (rightMask : top[(e 1).val]?.getD 0 = y) :
    Nonempty
      ({v : CategoryOrder model // v ≤ (show CategoryOrder model from tip 0) ∨ v ≤ tip 1} ≃o
       {v : CategoryOrder actual // v ≤ (show CategoryOrder actual from tip (e 0)) ∨ v ≤ tip (e 1)}) := by

  have agrees := template_agrees size modelSmall actualSmall e leftMask rightMask
  have transports (p q : Fin 12) (selected : pairPoints q) :
      (show CategoryOrder model from p) ≤ (show CategoryOrder model from q) ↔
      (show CategoryOrder actual from label e p) ≤ (show CategoryOrder actual from label e q) := by
    change (p=q ∨ strict (pairTemplateRows base x y) p.val q.val = true) ↔
      (label e p = label e q ∨
        strict (rowsFromLower 12 (base ++ top)) (label e p).val (label e q).val = true)
    rw [(label e).apply_eq_iff_eq, agrees p q selected]
  have membership (p : CategoryOrder model) :
      (p ≤ (show CategoryOrder model from tip 0) ∨ p ≤ (show CategoryOrder model from tip 1)) ↔
      ((show CategoryOrder actual from label e p) ≤ (show CategoryOrder actual from tip (e 0)) ∨
        (show CategoryOrder actual from label e p) ≤ (show CategoryOrder actual from tip (e 1))) := by
    simpa only [label_tip] using
      or_congr (transports p (tip 0) (Or.inr (Or.inl rfl)))
        (transports p (tip 1) (Or.inr (Or.inr rfl)))
  let labelling : CategoryOrder model ≃ CategoryOrder actual := label e
  refine ⟨⟨labelling.subtypeEquiv membership, ?_⟩⟩
  intro p q
  have kept : pairPoints q.val := by
    obtain ⟨index, name⟩ :=
      (finSumFinEquiv : (Fin 6 ⊕ Fin 6) ≃ Fin 12).surjective (show Fin 12 from q.val)
    rcases index with i | i
    · exact Or.inl ⟨i,name.symm⟩
    · have point : tip i = (show Fin 12 from q.val) := name
      rcases q.property with first | second
      · have first' : (show CategoryOrder model from tip i) ≤ (show CategoryOrder model from tip 0) :=
          point.symm ▸ first
        have same := le_antisymm first' (tip_maximal modelSmall model i first')
        exact Or.inr (Or.inl (point.symm.trans same))
      · have second' : (show CategoryOrder model from tip i) ≤ (show CategoryOrder model from tip 1) :=
          point.symm ▸ second
        have same := le_antisymm second' (tip_maximal modelSmall model i second')
        exact Or.inr (Or.inr (point.symm.trans same))
  exact (transports p.val q.val kept).symm

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

theorem ordinary_five_of_template {base top : Rows} {i j : Fin 6}
    (size : base.length = 6) (small : ∀ x ∈ base ++ top, x < 64)
    (ord : StrictOrder 12 (rowsFromLower 12 (base ++ top)))
    (six : (maxima (CategoryOrder ord)).card = 6) (distinct : i ≠ j)
    (checked : pairTemplateCheck base (top[i.val]?.getD 0) (top[j.val]?.getD 0) = true) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 5 := by
  let x := top[i.val]?.getD 0
  let y := top[j.val]?.getD 0
  have baseSmall : ∀ v ∈ base, v < 64 := fun v h => small v (List.mem_append_left _ h)
  have topSmall : ∀ a : Nat, top[a]?.getD 0 < 64 := by
    intro a
    cases index : top[a]? with
    | none => simp [index]
    | some v => simpa [index] using small v (List.mem_append_right _ (List.mem_of_getElem? index))
  have modelSmall : ∀ v ∈ base ++ [x,y], v < 64 := by
    intro v member
    rcases List.mem_append.mp member with initial | selected
    · exact baseSmall v initial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
      rcases selected with rfl | rfl
      · exact topSmall i.val
      · exact topSmall j.val
  let r := pairTemplateRows base x y
  obtain ⟨permutation, first, second⟩ := labels_for_tips i j distinct
  have firstMask : top[(permutation 0).val]?.getD 0 = x := by simp [first, x]
  have secondMask : top[(permutation 1).val]?.getD 0 = y := by simp [second, y]
  let model := template_is_order size modelSmall small ord permutation firstMask secondMask
  have contracts : greedyBeatContraction r 12
      ((List.range 12).filter (pairFilter r (tip 0) (tip 1))) = true := by
    simpa only [pairTemplateCheck, maskedGreedy_eq, pairMask_activePoints, r, x, y] using checked
  let points := (List.range 12).filter (pairFilter r (tip 0) (tip 1))
  have within : ∀ v ∈ points, v < 12 := fun _ hit => List.mem_range.mp (List.mem_filter.mp hit).1
  have room : points.length ≤ 12 + 1 := by
    have length := List.length_filter_le (pairFilter r (tip 0) (tip 1)) (List.range 12)
    simpa using length.trans (by simp : (List.range 12).length ≤ 12 + 1)
  have reduced := (greedyBeatContraction_iff model (fuel := 12)
    (List.nodup_range.filter _) within room).mp contracts
  let f := pairFilter r (tip 0) (tip 1)
  have upper := (activeContractible_full_filter_iff model f
    (fun p => model.toPartialOrder.le p (tip 0) ∨ model.toPartialOrder.le p (tip 1))
    (fun p => by
      change f p.val = true ↔
        ((show Fin 12 from p) = tip 0 ∨ strict r p.val (tip 0).val = true) ∨
        (show Fin 12 from p) = tip 1 ∨ strict r p.val (tip 1).val = true
      simp [f, pairFilter, Bool.or_eq_true, Fin.ext_iff])).mp reduced
  let chart := {p : CategoryOrder model //
    p ≤ (show CategoryOrder model from tip 0) ∨ p ≤ (show CategoryOrder model from tip 1)}
  have upper' : ContractibleSpace (WithUpperSet chart) := upper
  have lower := (contractible_upperSet_iff_lowerSet chart).mp upper'
  obtain ⟨transport⟩ := template_order_iso size modelSmall small model ord permutation firstMask secondMask
  have live := (Homeomorph.contractibleSpace_iff (lowerSetHomeomorph transport)).mp lower
  rw [← first, ← second] at distinct
  have bound := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair
    (tip_maximal small ord (permutation 0)) (tip_maximal small ord (permutation 1))
    (fun same => distinct (tip_injective same)) live
  rwa [six] at bound

#print axioms ordinary_five_of_template

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
