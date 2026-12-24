module

public import FiniteTopologyDeepEightTargetCore

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open Set Topology ContinuousMap ObstructionStructure

set_option linter.style.haveILetI false

/-- A contractible union of two principal downsets can replace the two
individual members of the standard cover by maximal downsets. -/
theorem merged_categorical_downsets_cover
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

def pairChartLabels (r : Rows) (active : List Nat) (a b : Nat) : List Nat :=
  active.filter fun x => ((x == a) || strict r x a) || ((x == b) || strict r x b)

private theorem chartLabels_spec {n : Nat} {r : Rows} (order : StrictOrder n r)
    {active : List Nat} (a b x : ActiveVertices n active) :
    x.val.val ∈ pairChartLabels r active a.val.val b.val.val ↔
      (activeOrder order active).le x a ∨ (activeOrder order active).le x b := by
  simp only [pairChartLabels, List.mem_filter, x.property, true_and, Bool.or_eq_true, beq_iff_eq]
  exact or_congr (or_congr Fin.ext_iff.symm Iff.rfl) (or_congr Fin.ext_iff.symm Iff.rfl)

private theorem chart_topology_categorical {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {a b : P} (contractible : ContractibleSpace (WithLowerSet Q))
    (chartOrder : {z : P // z ≤ a ∨ z ≤ b} ≃o Q) :
    IsCategoricalOpen {z : WithLowerSet P | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  let W : Set (WithLowerSet P) := {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  let view : W ≃o {z : P // z ≤ a ∨ z ≤ b} :=
    ⟨⟨fun z => ⟨z.val.ofLowerSet, z.property⟩, fun z => ⟨WithLowerSet.toLowerSet z.val,z.property⟩,
      fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩, Iff.rfl⟩
  let labels := view.trans chartOrder
  let into : Q →o P :=
    ⟨fun q => (labels.symm q).val.ofLowerSet, fun _ _ le => labels.symm.monotone le⟩
  let home := lowerSetHomeomorph labels
  let chartMap : C(WithLowerSet W, WithLowerSet Q) := ⟨home, home.continuous⟩
  let lift : C(W, WithLowerSet Q) := chartMap.comp (liftLowerSubspace W)
  let back := WithLowerSet.map into
  obtain ⟨q, homotopy⟩ :=
    (@contractible_iff_id_nullhomotopic (WithLowerSet Q) inferInstance).mp contractible
  have incl : (back.comp (ContinuousMap.id (WithLowerSet Q))).comp lift =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(W, WithLowerSet P)) := by
    ext z : 1
    change WithLowerSet.toLowerSet ((labels.symm (labels z)).val.ofLowerSet) = z.val
    rw [labels.symm_apply_apply]
    rfl
  have finish : (back.comp (const (WithLowerSet Q) q)).comp lift =
      const W (back q) := by ext z : 1; rfl
  have combined := ((Homotopic.refl back).comp homotopy).comp (Homotopic.refl lift)
  rw [incl, finish] at combined
  exact ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ le h => h.imp le.trans le.trans),
    back q, combined⟩

/-- An evaluated contraction of the union of two maximal downsets is a
sound certificate that a saturated ordinary-category lower bound fails. -/
theorem pairChartContraction_reduces_cover {n : Nat} {r : Rows} (order : StrictOrder n r)
    {active : List Nat} (unique : active.Nodup) (bounded : ∀ x ∈ active, x < n)
    (a b : ActiveVertices n active) (different : a ≠ b)
    (aMax : @IsMax _ (activeOrder order active).toLE a)
    (bMax : @IsMax _ (activeOrder order active).toLE b)
    (checked : greedyBeatContraction r (pairChartLabels r active a.val.val b.val.val).length
      (pairChartLabels r active a.val.val b.val.val) = true) :
    @HasCategoricalOpenCover (WithLowerSet (ActiveVertices n active))
      (@WithLowerSet.instTopologicalSpace (ActiveVertices n active) (activeOrder order active).toPreorder)
      ((@maxima (ActiveVertices n active) inferInstance (activeOrder order active)).card - 1) := by
  classical
  let P := ActiveVertices n active
  let baseOrder : PartialOrder P := activeOrder order active
  letI : PartialOrder P := baseOrder
  let chart := pairChartLabels r active a.val.val b.val.val
  let Q := ActiveVertices n chart
  let restrictedOrder : PartialOrder Q := activeOrder order chart
  letI : PartialOrder Q := restrictedOrder
  let inUnion : P → Prop := fun z => baseOrder.le z a ∨ baseOrder.le z b
  have inside : chart.Sublist active := List.filter_sublist
  have check : ActiveContractible order chart :=
    (greedyBeatContraction_iff order (unique.sublist inside)
      (fun x hx => bounded x (inside.subset hx)) (Nat.le_succ _)).mp checked
  have checkLower : @ContractibleSpace (WithLowerSet Q) (@WithLowerSet.instTopologicalSpace Q restrictedOrder.toPreorder) :=
    (@contractible_upperSet_iff_lowerSet Q restrictedOrder _).mp check
  let labels : @OrderIso (Subtype inUnion) Q
      (@Subtype.partialOrder P baseOrder inUnion).toLE restrictedOrder.toLE :=
    ⟨⟨fun z => ⟨z.val.val, (chartLabels_spec order a b z.val).mpr z.property⟩,
      fun x =>
        let p : P := ⟨x.val, inside.subset x.property⟩
        ⟨p, (chartLabels_spec order a b p).mp x.property⟩,
      fun _ => Subtype.ext (Subtype.ext rfl),
      fun _ => Subtype.ext rfl⟩, Iff.rfl⟩
  exact @merged_categorical_downsets_cover P baseOrder _ a b aMax bMax different
    (@chart_topology_categorical P Q baseOrder restrictedOrder a b checkLower labels)

#print axioms merged_categorical_downsets_cover
#print axioms pairChartContraction_reduces_cover

end FiniteTopology.DeepEightScreen
