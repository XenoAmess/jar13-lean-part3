module

public import FiniteTopologyLSWeakDeletionHighTargetHexagon
public import FiniteTopologyLSWeakDeletionHighTargetHasseForest
import all FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest

@[expose] public section

namespace FiniteTopology.ChainIntervals
open Set Topology SimpleGraph ObstructionStructure
universe u v

def LinearIntervals (C : Type v) [PartialOrder C] : Prop :=
  ∀ {s t x y : C}, s ≤ x → x ≤ t → s ≤ y → y ≤ t → x ≤ y ∨ y ≤ x

/-- Detect a specified cover on the Hasse graph by counting traversals
of that cover along intervals, with coefficients in the two-element field. -/
theorem edge_detector {C : Type v} [PartialOrder C]
    (line : LinearIntervals C) {p a : C} (pa : p ⋖ a) :
    ∃ c : BinaryOneCocycle C, ∀ {s t : C}, s ⋖ t →
      c.weight s t = freeEdgeWeight p a s t := by
  classical
  let w (s t : C) : ZMod 2 := if s ≤ p ∧ a ≤ t then 1 else 0
  refine ⟨⟨w, ?_⟩, ?_⟩
  · intro s t u st tu
    by_cases h : s ≤ p ∧ a ≤ u
    · rcases line st tu h.1 (pa.lt.le.trans h.2) with tp | pt
      · have no : ¬ a ≤ t := fun at' => pa.lt.not_ge (at'.trans tp)
        simp [w, h.1, h.2, tp, no]
      · by_cases tp : t ≤ p
        · have no : ¬ a ≤ t := fun at' => pa.lt.not_ge (at'.trans tp)
          simp [w, h.1, h.2, tp, no]
        · have at' : a ≤ t := by
            rcases line (h.1.trans pa.lt.le) h.2 st tu with r | r
            · exact r
            · exact (r.eq_of_not_lt (fun ta => pa.2 (lt_of_le_not_ge pt tp) ta)).ge
          simp [w, h.1, h.2, tp, at']
    · have l : ¬ (s ≤ p ∧ a ≤ t) := fun e => h ⟨e.1, e.2.trans tu⟩
      have r : ¬ (t ≤ p ∧ a ≤ u) := fun e => h ⟨st.trans e.1, e.2⟩
      simp only [w, ite_eq_right h, ite_eq_right l, ite_eq_right r, zero_add]
  · intro s t st
    have equiv : (s ≤ p ∧ a ≤ t) ↔ s = p ∧ t = a := by
      constructor
      · rintro ⟨sp, at'⟩
        exact ⟨sp.eq_of_not_lt (fun lt => st.2 lt (pa.lt.trans_le at')),
          (at'.eq_of_not_lt (fun lt => st.2 (sp.trans_lt pa.lt) lt)).symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨le_rfl, le_rfl⟩
    simp only [w, freeEdgeWeight, equiv]

/-- Exactness of ambient cocycles on the lower set suffices. -/
theorem forest_of_potentials {C : Type v} [PartialOrder C]
    (line : LinearIntervals C) {S : Set C} (lower : IsLowerSet S)
    (potentials : ∀ c : BinaryOneCocycle C, ∃ f : S → ZMod 2,
      ∀ q r : S, q ≤ r → c.weight q.val r.val = f q + f r) :
    (hasse S).IsAcyclic := by
  classical
  have lift {q r : S} (qr : q ⋖ r) : q.val ⋖ r.val :=
    ⟨qr.lt, fun z qz zr => @qr.2 ⟨z, lower zr.le r.property⟩ qz zr⟩
  have bridge {p a : S} (pa : p ⋖ a) : (hasse S).IsBridge s(p, a) := by
    obtain ⟨c, formula⟩ := edge_detector line (lift pa)
    obtain ⟨f, exactOn⟩ := potentials c
    have weights {q r : S} (qr : q ⋖ r) :
        freeEdgeWeight p.val a.val q.val r.val = f q + f r :=
      (formula (lift qr)).symm.trans (exactOn q r qr.lt.le)
    have selfZero (z : ZMod 2) : z + z = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have distinct : f p ≠ f a := by
      intro eq
      have one := weights pa
      rw [eq, selfZero] at one
      simp [freeEdgeWeight] at one
    refine isBridge_of_potential (G := hasse S) (Or.inl pa) f distinct ?_
    have same {q r : S} (qr : q ⋖ r) (avoid : s(p, a) ≠ s(q, r)) : f q = f r := by
      have no : ¬ (q.val = p.val ∧ r.val = a.val) := by
        rintro ⟨qp, ra⟩
        exact avoid (by rw [show q = p from Subtype.ext qp, show r = a from Subtype.ext ra])
      have eq := weights qr
      simp only [freeEdgeWeight, ite_eq_right no] at eq
      have h := congrArg (fun z : ZMod 2 => z + f r) eq
      simpa only [zero_add, add_assoc, selfZero, add_zero] using h.symm
    intro q r adj avoid
    rcases adj with qr | rq
    · exact same qr avoid
    · exact (same rq (by simpa only [Sym2.eq_swap] using avoid)).symm
  intro y path cyc
  obtain ⟨p, q, edge, _, _⟩ := cycle_has_edge_away_from cyc id Function.injective_id y
  rcases path.adj_of_mem_edges edge with pq | qp
  · have mem : s(p, q) ∈ (hasse S).edgeSet := Or.inl pq
    exact (isBridge_iff_forall_cycle_notMem mem).mp (bridge pq) path cyc edge
  · have mem : s(q, p) ∈ (hasse S).edgeSet := Or.inl qp
    have bad := (isBridge_iff_forall_cycle_notMem mem).mp (bridge qp) path cyc
    exact bad (by simpa only [Sym2.eq_swap] using edge)

/-- The categorical-open criterion has no height bound. -/
theorem categorical_iff_forest {C : Type v} [PartialOrder C] [Finite C]
    (line : LinearIntervals C) (base : C)
    (paths : ∀ y : C, (comparabilitySetoid C).r y base)
    {S : Set C} (lower : IsLowerSet S) :
    IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S) ↔ (hasse S).IsAcyclic := by
  refine ⟨fun h => forest_of_potentials line lower ?_, hasseForest_isCategoricalOpen base paths S lower⟩
  intro c
  obtain ⟨f, pot⟩ := c.exact_on_categoricalOpen h
  exact ⟨fun q => f q.val, fun q r qr => pot qr q.property r.property⟩

/-- The ordinary cover of the source transfers to every connected
survivor retract whose intervals are chains. -/
theorem transfer {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Finite C]
    (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    (line : LinearIntervals C) (base : C)
    (paths : ∀ y : C, (comparabilitySetoid C).r y base)
    {a : Nat} (before : HasCategoricalOpenCover (WithLowerSet P) a) :
    HasCategoricalOpenCover (WithLowerSet C) a := by
  apply diagram.hasCategoricalOpenCover_of_maxima_transfer ?_ before
  intro U categorical
  let S : Set C := {y | WithLowerSet.toLowerSet (diagram.toSource y) ∈ U}
  have lower : IsLowerSet S := fun y z yz hz =>
    (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) (diagram.toSource.monotone yz) hz
  refine ⟨WithLowerSet.ofLowerSet ⁻¹' S, (categorical_iff_forest line base paths lower).mpr ?_,
    fun _ _ h => h⟩
  apply forest_of_potentials line lower
  intro c
  obtain ⟨ext, agrees⟩ := WeakDeletionOrderRetract.liftOne diagram weak c
  obtain ⟨pot, exactOn⟩ := ext.exact_on_categoricalOpen categorical
  refine ⟨fun q => pot (diagram.toSource q.val), ?_⟩
  intro q r qr
  simpa only [agrees] using exactOn (diagram.toSource.monotone qr) q.property r.property

#print axioms edge_detector
#print axioms forest_of_potentials
#print axioms categorical_iff_forest
#print axioms transfer
end FiniteTopology.ChainIntervals
