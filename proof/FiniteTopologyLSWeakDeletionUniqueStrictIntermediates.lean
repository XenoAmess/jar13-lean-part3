module

public import Batteries.Tactic.OpenPrivate
public import FiniteTopologyLSWeakDeletionMiddleIncidentForest
import all FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions

@[expose] public section

namespace FiniteTopology

open Set Topology SimpleGraph ObstructionStructure
open private isBridge_of_potential from FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest

universe u v

/-- Each strict interval contains at most one intermediate point. -/
def HasUniqueStrictIntermediates (C : Type*) [LT C] : Prop :=
  ∀ ⦃a b p q : C⦄, a < p → p < b → a < q → q < b → p = q

/-- Two distinct points have a strict common lower and a strict common upper bound. -/
def HasStrictDiamond (C : Type*) [LT C] : Prop :=
  ∃ p q : C, p ≠ q ∧ (∃ a : C, a < p ∧ a < q) ∧ (∃ b : C, p < b ∧ q < b)

open Classical in
noncomputable def extendCoverWeights {C : Type*} [PartialOrder C]
    (w : C → C → ZMod 2) (a b : C) : ZMod 2 :=
  if h : ∃ z, a < z ∧ z < b then w a (Classical.choose h) + w (Classical.choose h) b else w a b

/-- In an order with unique strict intermediates, arbitrary cover weights
extend to binary cocycles. A noncover uses the two weights across its sole intermediate. -/
noncomputable def BinaryOneCocycle.ofCoverWeights {C : Type*} [PartialOrder C]
    (unique : HasUniqueStrictIntermediates C) (w : C → C → ZMod 2)
    (diag : ∀ a, w a a = 0) : BinaryOneCocycle C := by
  classical
  have diagExtended (a : C) : extendCoverWeights w a a = 0 := by
    have no : ¬ ∃ z, a < z ∧ z < a := fun ⟨_, az, za⟩ => (az.trans za).false
    simpa [extendCoverWeights, no] using diag a
  refine ⟨extendCoverWeights w, fun {a b c} ab bc => ?_⟩
  rcases lt_or_eq_of_le ab with ab | rfl
  · rcases lt_or_eq_of_le bc with bc | rfl
    · have middle : ∃ z, a < z ∧ z < c := ⟨b, ab, bc⟩
      have chosen := Classical.choose_spec middle
      have picked : Classical.choose middle = b := unique chosen.1 chosen.2 ab bc
      have first : ¬ ∃ z, a < z ∧ z < b := by
        rintro ⟨z, az, zb⟩
        exact zb.ne (unique az (zb.trans bc) ab bc)
      have second : ¬ ∃ z, b < z ∧ z < c := by
        rintro ⟨z, bz, zc⟩
        exact bz.ne (unique ab bc (ab.trans bz) zc)
      simp only [extendCoverWeights, dif_neg first, dif_neg second, dif_pos middle, picked]
    · rw [diagExtended, add_zero]
  · rw [diagExtended, zero_add]

theorem BinaryOneCocycle.ofCoverWeights_at_cover {C : Type*} [PartialOrder C]
    (unique : HasUniqueStrictIntermediates C) (w : C → C → ZMod 2)
    (diag : ∀ a, w a a = 0) {a b : C} (ab : a ⋖ b) :
    (BinaryOneCocycle.ofCoverWeights unique w diag).weight a b = w a b := by
  have no : ¬ ∃ z, a < z ∧ z < b := fun ⟨_, az, zb⟩ => ab.2 az zb
  simp [BinaryOneCocycle.ofCoverWeights, extendCoverWeights, no]

/-- A categorical source chart restricts to a Hasse forest on a survivor retract
with at most one strict intermediate in each interval. -/
theorem WeakDeletionOrderRetract.hasseForest_of_uniqueStrictIntermediates
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    (unique : HasUniqueStrictIntermediates C)
    {U : Set (WithLowerSet P)} (categorical : IsCategoricalOpen U) :
    let S : Set C := {z | WithLowerSet.toLowerSet (diagram.toSource z) ∈ U}
    (hasse S).IsAcyclic := by
  classical
  intro S
  have lower : IsLowerSet S := fun p q pq hq =>
    (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) (diagram.toSource.monotone pq) hq
  have liftCover {p q : S} (pq : p ⋖ q) : p.val ⋖ q.val :=
    ⟨pq.lt, fun z pz zq => @pq.2 ⟨z, lower zq.le q.property⟩ pz zq⟩
  have forward {a b : S} (ab : a ⋖ b) : (hasse S).IsBridge s(a,b) := by
    let indicator (p q : C) : ZMod 2 := if p = a.val ∧ q = b.val then 1 else 0
    have diag (p : C) : indicator p p = 0 := by
      have distinct : a.val ≠ b.val := (liftCover ab).lt.ne
      have impossible : ¬ (p = a.val ∧ p = b.val) :=
        fun ⟨pa, pb⟩ => distinct (pa.symm.trans pb)
      simp only [indicator, if_neg impossible]
    let cocycle := BinaryOneCocycle.ofCoverWeights unique indicator diag
    obtain ⟨extension, agrees⟩ := WeakDeletionOrderRetract.liftOne diagram weak cocycle
    obtain ⟨potential, exactOn⟩ := extension.exact_on_categoricalOpen categorical
    let f (z : S) := potential (diagram.toSource z.val)
    have weight {p q : S} (pq : p ⋖ q) : indicator p.val q.val = f p + f q := by
      have eq := exactOn (diagram.toSource.monotone pq.lt.le) p.property q.property
      rw [agrees, BinaryOneCocycle.ofCoverWeights_at_cover unique indicator diag (liftCover pq)] at eq
      exact eq
    have selfZero (z : ZMod 2) : z + z = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have distinct : f a ≠ f b := by
      intro same
      have one := weight ab
      rw [same, selfZero] at one
      simp [indicator] at one
    refine isBridge_of_potential (G := hasse S) (Or.inl ab) f distinct ?_
    have equal {p q : S} (pq : p ⋖ q) (avoid : s(a,b) ≠ s(p,q)) : f p = f q := by
      have away : ¬ (p.val = a.val ∧ q.val = b.val) := by
        rintro ⟨pa, qb⟩
        exact avoid (by rw [show p = a from Subtype.ext pa, show q = b from Subtype.ext qb])
      have zero := weight pq
      simp only [indicator, if_neg away] at zero
      have added := congrArg (fun z : ZMod 2 => z + f q) zero
      simpa only [zero_add, add_assoc, selfZero, add_zero] using added.symm
    intro p q adjacent avoid
    rcases adjacent with pq | qp
    · exact equal pq avoid
    · exact (equal qp (by simpa only [Sym2.eq_swap] using avoid)).symm
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b adjacent
  rcases adjacent with ab | ba
  · exact forward ab
  · rw [Sym2.eq_swap]
    exact forward ba

/-- Ordinary covers transfer through weak deletion to a connected retract
with at most one strict intermediate in each interval. -/
theorem WeakDeletionOrderRetract.hasCategoricalOpenCover_of_uniqueStrictIntermediates
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Finite C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (base : C) (paths : ∀ z : C, (comparabilitySetoid C).r z base)
    (unique : HasUniqueStrictIntermediates C)
    {k : Nat} (before : HasCategoricalOpenCover (WithLowerSet P) k) :
    HasCategoricalOpenCover (WithLowerSet C) k := by
  apply diagram.hasCategoricalOpenCover_of_maxima_transfer ?_ before
  intro U categorical
  let S : Set C := {z | WithLowerSet.toLowerSet (diagram.toSource z) ∈ U}
  have lower : IsLowerSet S := fun p q pq hq =>
    (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) (diagram.toSource.monotone pq) hq
  exact ⟨WithLowerSet.ofLowerSet ⁻¹' S, hasseForest_isCategoricalOpen base paths S lower
    (diagram.hasseForest_of_uniqueStrictIntermediates weak unique categorical), fun _ _ h => h⟩

/-- A strict rise in ordinary category requires a strict interval containing
two distinct intermediate points in the actual survivor. -/
theorem strictDiamond_of_ordinary_rise_weakDeletion
    {P : Type u} [PartialOrder P] [Finite P] (x : P) (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {a b : Nat} (rise : a < b)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {z : P // z ≠ x}) b) :
    HasStrictDiamond {z : P // z ≠ x} := by
  classical
  let Q := {z : P // z ≠ x}
  obtain ⟨base⟩ : Nonempty Q := nonempty_delete_weakPoint x weak
  have conn : orderComponentCount Q = 1 := (orderComponentCount_delete_weakPoint x weak).trans connected
  have paths := (orderComponentCount_eq_one_iff_connected base).mp conn
  by_contra noDiamond
  have unique : HasUniqueStrictIntermediates Q := by
    intro lower upper p q lp pu lq qu
    by_contra different
    exact noDiamond ⟨p, q, different, ⟨lower, lp, lq⟩, ⟨upper, pu, qu⟩⟩
  exact after.2 a rise ((WeakDeletionOrderRetract.identity x).hasCategoricalOpenCover_of_uniqueStrictIntermediates
    weak base paths unique before.1)

/-- With exactly two middle points, a strict ordinary rise requires
a common minimum and a common maximum for those same two points. -/
theorem twoMiddle_ordinary_rise_requires_commonExtrema
    {P : Type u} [PartialOrder P] [Finite P] (x : P) (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {m n : {z : P // z ≠ x}} (mn : m ≠ n)
    (only : ∀ z : {z : P // z ≠ x}, IsMiddle z → z = m ∨ z = n)
    {a b : Nat} (rise : a < b) (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {z : P // z ≠ x}) b) :
    let Q := {z : P // z ≠ x}
    ¬ m ≤ n ∧ ¬ n ≤ m ∧
      (∃ l : Q, IsMin l ∧ l < m ∧ l < n) ∧ (∃ u : Q, IsMax u ∧ m < u ∧ n < u) := by
  obtain ⟨notForward, notBackward, _⟩ :=
    twoMiddle_ordinary_rise_requires_commonHasseNeighbors x weak connected mn only rise before after
  obtain ⟨p, q, pq, ⟨l, lp, lq⟩, ⟨u, pu, qu⟩⟩ :=
    strictDiamond_of_ordinary_rise_weakDeletion x weak connected rise before after
  have pMid : IsMiddle p := ⟨fun h => h.not_lt lp, fun h => h.not_lt pu⟩
  have qMid : IsMiddle q := ⟨fun h => h.not_lt lq, fun h => h.not_lt qu⟩
  have common : (l < m ∧ l < n) ∧ (m < u ∧ n < u) := by
    rcases only p pMid with rfl | rfl <;> rcases only q qMid with rfl | rfl
    · exact (pq rfl).elim
    · exact ⟨⟨lp, lq⟩, ⟨pu, qu⟩⟩
    · exact ⟨⟨lq, lp⟩, ⟨qu, pu⟩⟩
    · exact (pq rfl).elim
  have minimal : IsMin l := Classical.byContradiction fun no =>
    (only l ⟨no, fun h => h.not_lt common.1.1⟩).elim common.1.1.ne common.1.2.ne
  have maximal : IsMax u := Classical.byContradiction fun no =>
    (only u ⟨fun h => h.not_lt common.2.1, no⟩).elim common.2.1.ne.symm common.2.2.ne.symm
  exact ⟨notForward, notBackward, ⟨l, minimal, common.1⟩, ⟨u, maximal, common.2⟩⟩

#print axioms BinaryOneCocycle.ofCoverWeights
#print axioms WeakDeletionOrderRetract.hasseForest_of_uniqueStrictIntermediates
#print axioms WeakDeletionOrderRetract.hasCategoricalOpenCover_of_uniqueStrictIntermediates
#print axioms strictDiamond_of_ordinary_rise_weakDeletion
#print axioms twoMiddle_ordinary_rise_requires_commonExtrema

end FiniteTopology
