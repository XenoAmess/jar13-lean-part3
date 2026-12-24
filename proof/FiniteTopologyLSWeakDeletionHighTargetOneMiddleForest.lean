module

public import FiniteTopologyLS
public import FiniteTopologyLSCupSquare
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetHasseForest
public import FiniteTopologyLSWeakDeletionHighTargetHexagon
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyOrderComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology SimpleGraph ObstructionStructure

universe u v

/-- An edge detected by a vertex potential and no other edge is a bridge. -/
private theorem isBridge_of_potential
    {V A : Type*} {G : SimpleGraph V} {p a : V} (adj : G.Adj p a) (f : V → A)
    (distinct : f p ≠ f a)
    (equal : ∀ {u v : V}, G.Adj u v → s(p, a) ≠ s(u, v) → f u = f v) :
    G.IsBridge s(p, a) := by
  apply isBridge_iff_forall_walk_mem_edges.mpr
  intro path
  apply Classical.byContradiction
  intro absent
  have along {x y : V} (walk : G.Walk x y) (avoid : s(p, a) ∉ walk.edges) : f x = f y := by
    induction walk with
    | nil => rfl
    | @cons x t y xy tail ih =>
      simp only [Walk.edges_cons, List.mem_cons, not_or] at avoid
      exact (equal xy avoid.1).trans (ih avoid.2)
  exact distinct (along path absent)

/-- A simple cycle has an edge with both endpoints away from any given center. -/
private theorem cycle_has_edge_away_from {V A : Type*} {G : SimpleGraph V} {u : V}
    {path : G.Walk u u} (cycle : path.IsCycle) (map : V → A)
    (injective : Function.Injective map) (center : A) :
    ∃ s t : V, s(s, t) ∈ path.edges ∧ map s ≠ center ∧ map t ≠ center := by
  by_contra! all
  have length := cycle.three_le_length
  match path with
  | .nil => simp at length
  | .cons _ .nil => simp at length
  | .cons _ (.cons _ .nil) => simp at length
  | .cons' a b _ ab (.cons' _ c _ bc (.cons' _ d _ cd tail)) =>
    have first := all a b (by simp [Walk.edges_cons])
    have second := all b c (by simp [Walk.edges_cons])
    have third := all c d (by simp [Walk.edges_cons])
    have nd := cycle.isTrail.edges_nodup
    simp only [Walk.edges_cons, List.nodup_cons] at nd
    by_cases bm : map b = center
    · have cm : map c ≠ center := fun eq => bc.ne (injective (bm.trans eq.symm))
      have dm := third cm
      have eq : b = d := injective (bm.trans dm.symm)
      subst d
      exact nd.2.1 (by simp [Sym2.eq_swap])
    · have am : map a = center := Classical.byContradiction (fun am => bm (first am))
      have cm := second bm
      have eq : a = c := injective (am.trans cm.symm)
      subst c
      exact nd.1 (by simp [Sym2.eq_swap])

/-- A strict cover edge off the single middle point is a bridge in the
restriction of any categorical source chart. -/
private theorem WeakDeletionOrderRetract.isBridge_hasse_of_open
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    (m : C) (only : ∀ y, IsMiddle y → y = m)
    {U : Set (WithLowerSet P)} (categorical : IsCategoricalOpen U) :
    let S : Set C := {y | WithLowerSet.toLowerSet (diagram.toSource y) ∈ U}
    ∀ {p a : S}, p ⋖ a → p.val ≠ m → a.val ≠ m → (hasse S).IsBridge s(p, a) := by
  classical
  intro S p a pa pmid amid
  have lower : IsLowerSet S := fun y z yz hz =>
    (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) (diagram.toSource.monotone yz) hz
  have cov : p.val ⋖ a.val := ⟨pa.lt, fun q pq qa => @pa.2 ⟨q, lower qa.le a.property⟩ pq qa⟩
  have pm : IsMin p.val := by
    by_contra h
    exact pmid (only p.val ⟨h, fun mx => mx.not_lt cov.lt⟩)
  have am : IsMax a.val := by
    by_contra h
    exact amid (only a.val ⟨fun mn => mn.not_lt cov.lt, h⟩)
  obtain ⟨co, formula⟩ := exists_free_edge_characteristic_cocycle pm am cov.lt
    (fun _ h => cov.2 h.1 h.2)
  obtain ⟨ext, agrees⟩ := WeakDeletionOrderRetract.liftOne diagram weak co
  obtain ⟨pot, exactOn⟩ := ext.exact_on_categoricalOpen categorical
  let f (q : S) := pot (diagram.toSource q.val)
  have weights {q r : S} (qr : q ≤ r) :
      freeEdgeWeight p.val a.val q.val r.val = f q + f r := by
    simpa only [agrees, formula] using exactOn (diagram.toSource.monotone qr) q.property r.property
  have selfZero (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have distinct : f p ≠ f a := by
    intro eq
    have one := weights pa.lt.le
    rw [eq, selfZero] at one
    simp [freeEdgeWeight] at one
  refine isBridge_of_potential (G := hasse S) (Or.inl pa) f distinct ?_
  have sameForLT {q r : S} (qr : q < r) (avoid : s(p, a) ≠ s(q, r)) : f q = f r := by
    have no : ¬ (q.val = p.val ∧ r.val = a.val) := by
      rintro ⟨qp, ra⟩
      exact avoid (by rw [show q = p from Subtype.ext qp, show r = a from Subtype.ext ra])
    have eq := weights qr.le
    simp only [freeEdgeWeight, if_neg no] at eq
    have h := congrArg (fun z : ZMod 2 => z + f r) eq
    simpa only [zero_add, add_assoc, selfZero, add_zero] using h.symm
  intro q r adj avoid
  rcases adj with qr | rq
  · exact sameForLT qr.lt avoid
  · exact (sameForLT rq.lt (by simpa only [Sym2.eq_swap] using avoid)).symm

/-- Ordinary-category covers transfer through a weak deletion to any
connected survivor retract with at most one middle point. -/
theorem WeakDeletionOrderRetract.hasCategoricalOpenCover_of_unique_middle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Finite C]
    (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    (base : C) (paths : ∀ y : C, (comparabilitySetoid C).r y base)
    (m : C) (only : ∀ y, IsMiddle y → y = m)
    {a : Nat} (before : HasCategoricalOpenCover (WithLowerSet P) a) :
    HasCategoricalOpenCover (WithLowerSet C) a := by
  apply diagram.hasCategoricalOpenCover_of_maxima_transfer ?_ before
  intro U categorical
  let S : Set C := {y | WithLowerSet.toLowerSet (diagram.toSource y) ∈ U}
  have lower : IsLowerSet S := fun y z yz hz =>
    (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) (diagram.toSource.monotone yz) hz
  have forest : (hasse S).IsAcyclic := by
    intro y path cyc
    obtain ⟨p, q, edge, pm, qm⟩ := cycle_has_edge_away_from cyc Subtype.val Subtype.val_injective m
    rcases path.adj_of_mem_edges edge with pq | qp
    · have mem : s(p, q) ∈ (hasse S).edgeSet := Or.inl pq
      exact (isBridge_iff_forall_cycle_notMem mem).mp
        (diagram.isBridge_hasse_of_open weak m only categorical pq pm qm) path cyc edge
    · have mem : s(q, p) ∈ (hasse S).edgeSet := Or.inl qp
      have bad := (isBridge_iff_forall_cycle_notMem mem).mp
        (diagram.isBridge_hasse_of_open weak m only categorical qp qm pm) path cyc
      exact bad (by simpa only [Sym2.eq_swap] using edge)
  exact ⟨WithLowerSet.ofLowerSet ⁻¹' S, hasseForest_isCategoricalOpen base paths S lower forest,
    fun _ _ h => h⟩

end FiniteTopology
