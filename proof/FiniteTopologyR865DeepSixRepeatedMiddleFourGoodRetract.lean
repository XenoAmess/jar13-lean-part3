module

public import FiniteTopologyR865DeepSixRepeatedMiddleLayout
public import FiniteTopologyR865DeepSixOriginalThresholdGeometry
public import FiniteTopologyLSDepthTwoExtremalCategories
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout

open Topology ObstructionStructure R490FloorChecks

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {P : Type*} [PartialOrder P] {t k : Nat}

def twoByFourRows : Rows := [60,60,0,0,0,0]

theorem twoByFourOrder : StrictOrder 6 twoByFourRows := orderCheck_sound (by decide +kernel)

local instance : DecidableEq (CategoryOrder twoByFourOrder) := inferInstanceAs (DecidableEq (Fin 6))

theorem two_by_four_order_iff (p q : CategoryOrder twoByFourOrder) :
    p ≤ q ↔ p = q ∨ (p.val < 2 ∧ 2 ≤ q.val) := by
  have checked : ∀ i j : Fin 6, strict twoByFourRows i.val j.val = true ↔ i.val < 2 ∧ 2 ≤ j.val := by
    decide +kernel
  exact or_congr Iff.rfl (checked (show Fin 6 from p) (show Fin 6 from q))

theorem two_by_four_has_floor_four {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder twoByFourOrder)) b) : 4 ≤ b :=
  branchFloorCheck_sound twoByFourOrder (by decide +kernel) cover

/-- Four selected peaks above both surviving minima give a retract of
the marked deletion. Other peaks over the outside minimum fold onto the
first selected peak. Excluded peaks and middle points fold to the other minimum. -/
theorem corner_target_floor_of_four_good_peaks (g : Layout P t k)
    {i j : Fin 3} (different : i ≠ j) (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    (others : ∀ l : Fin 3, l=i ∨ l=j ∨ l=2)
    (choose : Fin 4 ↪ Fin k) (good : ∀ a, g.low j ≤ g.peak (choose a) ∧ g.low 2 ≤ g.peak (choose a))
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet {p : P // p ≠ g.low i}) b) :
    4 ≤ b := by
  classical
  let Q := CategoryOrder twoByFourOrder
  let T := {p : P // p ≠ g.low i}
  have otherDistinct : g.low j ≠ g.low i := fun eq => different (g.low_injective eq).symm
  have outsideDistinct : g.low 2 ≠ g.low i := by
    intro eq
    have same := g.low_injective eq
    rcases cornerI with rfl | rfl <;> exact (by decide : (2 : Fin 3) ≠ _) same
  have jNotOutside : (2 : Fin 3) ≠ j := by
    rcases cornerJ with rfl | rfl <;> decide
  let y : T := ⟨g.low j,otherDistinct⟩
  let z : T := ⟨g.low 2,outsideDistinct⟩
  let cap (a : Fin 4) : T := ⟨g.peak (choose a),fun eq => Sum.inr_ne_inl (g.point.injective eq)⟩
  let pick (p : Q) : Fin 4 := ⟨p.val-2, by have := p.isLt; omega⟩
  let into : Q →o T :=
    ⟨fun p => if p.val=0 then y else if p.val=1 then z else cap (pick p), by
      intro p q related
      rcases (two_by_four_order_iff p q).mp related with rfl | ⟨ph, qh⟩
      · exact le_rfl
      · have q0 : q.val ≠ 0 := by omega
        have q1 : q.val ≠ 1 := by omega
        have left : p.val=0 ∨ p.val=1 := by omega
        rcases left with l | l
        · simpa only [l, q0, q1, ite_true, ite_false] using
            (show y ≤ cap (pick q) from (good (pick q)).1)
        · simpa [l, q0, q1] using (show z ≤ cap (pick q) from (good (pick q)).2)⟩
  let upperIndex (a : Fin 4) : Fin 6 := ⟨a.val+2, by have := a.isLt; omega⟩
  let label (p : P) : Fin 6 :=
    match g.point.symm p with
    | .inl l => if l=j then (0 : Fin 6) else (1 : Fin 6)
    | .inr (.inl _) => (0 : Fin 6)
    | .inr (.inr a) =>
      if g.low 2 ≤ g.peak a then
        if h : ∃ z, choose z = a then upperIndex (Classical.choose h) else upperIndex 0
      else (0 : Fin 6)
  have labelLow (a : Fin 3) : label (g.low a) = (if a=j then (0 : Fin 6) else 1) := by
    simp [label, low]
  have labelMid (a : Fin t) : label (g.mid a) = (0 : Fin 6) := by simp [label, mid]
  have labelPeak (a : Fin k) :
      label (g.peak a) = if g.low 2 ≤ g.peak a then
        if h : ∃ z, choose z = a then upperIndex (Classical.choose h) else upperIndex 0
      else (0 : Fin 6) := by
    unfold label
    rw [show g.point.symm (g.peak a) = .inr (.inr a) from g.point.symm_apply_apply _]
  have outsidePeak (a : Fin k) (absent : ¬g.low 2 ≤ g.peak a) :
      label (g.peak a) = (0 : Fin 6) := by
    rw [labelPeak, if_neg absent]
  have goodPeak (a : Fin k) (present : g.low 2 ≤ g.peak a) :
      2 ≤ (label (g.peak a)).val := by
    rw [labelPeak, if_pos present]
    split <;> simp [upperIndex]
  have selectedPeak (a : Fin 4) : label (g.peak (choose a)) = upperIndex a := by
    have found : ∃ s, choose s = choose a := ⟨a,rfl⟩
    rw [labelPeak, if_pos (good a).2, dif_pos found]
    exact congrArg upperIndex (choose.injective (Classical.choose_spec found))
  let fold : T →o Q :=
    ⟨fun p => label p.val, by
      intro p q le
      by_cases same : p = q
      · subst q; exact le_rfl
      have strict : p.val < q.val := lt_of_le_of_ne le (fun eq => same (Subtype.ext eq))
      change (show Q from label p.val) ≤ (show Q from label q.val)
      apply (two_by_four_order_iff _ _).mpr
      rcases g.roles q.val with ⟨l,lowQ⟩ | ⟨l,midQ⟩ | ⟨l,peakQ⟩
      · have below : p.val < g.low l := lowQ ▸ strict
        exact (below.not_ge (g.low_isMin l below.le)).elim
      · have below : p.val < g.mid l := midQ ▸ strict
        have only := (g.below_mid l p.val).mp below
        have eq : p.val = g.low j := by
          rcases cornerI with rfl | rfl <;> rcases cornerJ with rfl | rfl
          · exact (different rfl).elim
          · exact only.resolve_left p.property
          · exact only.resolve_right p.property
          · exact (different rfl).elim
        exact Or.inl (by rw [eq, midQ, labelLow, labelMid, if_pos rfl])
      · by_cases present : g.low 2 ≤ g.peak l
        · apply Or.inr
          refine ⟨?_, by rw [peakQ]; exact goodPeak l present⟩
          rcases g.roles p.val with ⟨a,lowP⟩ | ⟨a,midP⟩ | ⟨a,peakP⟩
          · rw [lowP, labelLow]
            split <;> decide
          · rw [midP, labelMid]
            decide
          · have edge : g.peak a < q.val := peakP ▸ strict
            exact (edge.not_ge (g.peak_isMax a edge.le)).elim
        · apply Or.inl
          rw [peakQ, outsidePeak l present]
          rcases g.roles p.val with ⟨a,lowP⟩ | ⟨a,midP⟩ | ⟨a,peakP⟩
          · rcases others a with rfl | rfl | rfl
            · exact (p.property lowP).elim
            · rw [lowP, labelLow, if_pos rfl]
            · exact (present (lowP ▸ peakQ ▸ strict.le)).elim
          · rw [midP, labelMid]
          · have edge : g.peak a < q.val := peakP ▸ strict
            exact (edge.not_ge (g.peak_isMax a edge.le)).elim⟩
  have fixed (p : Q) : fold (into p) = p := by
    apply Fin.ext
    change (label ((if p.val=0 then y else if p.val=1 then z else cap (pick p)) : T).val).val = p.val
    by_cases p0 : p.val=0
    · rw [if_pos p0]
      change (label (g.low j)).val = p.val
      rw [labelLow, if_pos rfl]
      exact p0.symm
    · by_cases p1 : p.val=1
      · rw [if_neg p0, if_pos p1]
        change (label (g.low 2)).val = p.val
        rw [labelLow, if_neg jNotOutside]
        exact p1.symm
      · rw [if_neg p0, if_neg p1]
        change (label (g.peak (choose (pick p)))).val = p.val
        rw [selectedPeak]
        exact Nat.sub_add_cancel (by omega)
  have coversQ := cover.of_retraction (WithLowerSet.map into) (WithLowerSet.map fold) (by
    ext p
    exact WithLowerSet.ofLowerSet.injective (fixed p.ofLowerSet))
  exact two_by_four_has_floor_four coversQ

#print axioms two_by_four_has_floor_four
#print axioms corner_target_floor_of_four_good_peaks

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout
