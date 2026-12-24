module

public import Batteries.Tactic.OpenPrivate
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest
public import FiniteTopologyWeakDeletionComponentEquivalence
public import FiniteTopologyLSWeakDeletionHighTargetHexagon
import all FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions

@[expose] public section

namespace FiniteTopology

open Set Topology SimpleGraph ObstructionStructure
open private isBridge_of_potential cycle_has_edge_away_from from FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest

universe u v

/-- The subgraph of the Hasse graph formed by covers incident to a middle point. -/
def middleIncidentHasse (C : Type*) [PartialOrder C] : SimpleGraph C where
  Adj a b := (hasse C).Adj a b ∧ (IsMiddle a ∨ IsMiddle b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem WeakDeletionOrderRetract.exposedCover_isBridge
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {U : Set (WithLowerSet P)} (categorical : IsCategoricalOpen U) :
    let S : Set C := {z | WithLowerSet.toLowerSet (diagram.toSource z) ∈ U}
    ∀ {a b : S}, a ⋖ b → a.val ⋖ b.val → IsMin a.val → IsMax b.val → (hasse S).IsBridge s(a,b) := by
  classical
  intro S a b ab cov amin bmax
  obtain ⟨c, formula⟩ := exists_free_edge_characteristic_cocycle amin bmax cov.lt
    (fun _ h => cov.2 h.1 h.2)
  obtain ⟨extension, agrees⟩ := WeakDeletionOrderRetract.liftOne diagram weak c
  obtain ⟨potential, exactOn⟩ := extension.exact_on_categoricalOpen categorical
  let f (z : S) := potential (diagram.toSource z.val)
  have weight {p q : S} (pq : p ≤ q) :
      freeEdgeWeight a.val b.val p.val q.val = f p + f q := by
    simpa only [agrees, formula] using exactOn (diagram.toSource.monotone pq) p.property q.property
  have selfZero (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have distinct : f a ≠ f b := by
    intro same
    have one := weight ab.lt.le
    rw [same, selfZero] at one
    simp [freeEdgeWeight] at one
  refine isBridge_of_potential (G := hasse S) (Or.inl ab) f distinct ?_
  have equal {p q : S} (pq : p ≤ q) (avoid : s(a,b) ≠ s(p,q)) : f p = f q := by
    have away : ¬ (p.val = a.val ∧ q.val = b.val) := by
      rintro ⟨pa, qb⟩
      exact avoid (by rw [show p = a from Subtype.ext pa, show q = b from Subtype.ext qb])
    have zero := weight pq
    simp only [freeEdgeWeight, if_neg away] at zero
    have added := congrArg (fun z : ZMod 2 => z + f q) zero
    simpa only [zero_add, add_assoc, selfZero, add_zero] using added.symm
  intro p q adjacent avoid
  rcases adjacent with pq | qp
  · exact equal pq.lt.le avoid
  · exact (equal qp.lt.le (by simpa only [Sym2.eq_swap] using avoid)).symm

/-- The Hasse forest condition on the middle-incident edges is sufficient for
ordinary covers to transfer to a connected retract of a weak-point deletion. -/
theorem WeakDeletionOrderRetract.hasCategoricalOpenCover_of_middleIncidentForest
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Finite C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (base : C) (paths : ∀ z : C, (comparabilitySetoid C).r z base)
    (middleForest : (middleIncidentHasse C).IsAcyclic)
    {a : Nat} (before : HasCategoricalOpenCover (WithLowerSet P) a) :
    HasCategoricalOpenCover (WithLowerSet C) a := by
  classical
  apply diagram.hasCategoricalOpenCover_of_maxima_transfer ?_ before
  intro U categorical
  let S : Set C := {z | WithLowerSet.toLowerSet (diagram.toSource z) ∈ U}
  have lower : IsLowerSet S := fun p q pq hq =>
    (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) (diagram.toSource.monotone pq) hq
  have liftCover {p q : S} (pq : p ⋖ q) : p.val ⋖ q.val :=
    ⟨pq.lt, fun z pz zq => @pq.2 ⟨z, lower zq.le q.property⟩ pz zq⟩
  have offMiddle {p q : S} (pq : p ⋖ q) (pm : ¬ IsMiddle p.val) (qm : ¬ IsMiddle q.val) :
      (hasse S).IsBridge s(p,q) := by
    have pmin : IsMin p.val := Classical.byContradiction fun no =>
      pm ⟨no, fun mx => mx.not_lt pq.lt⟩
    have qmax : IsMax q.val := Classical.byContradiction fun no =>
      qm ⟨fun mn => mn.not_lt pq.lt, no⟩
    exact diagram.exposedCover_isBridge weak categorical pq (liftCover pq) pmin qmax
  let H := middleIncidentHasse C
  have Sforest : (hasse S).IsAcyclic := by
    intro y walk cycle
    have included (p q : S) (edge : s(p,q) ∈ walk.edges) : s(p,q) ∈ (H.induce S).edgeSet := by
      have adjacent := walk.adj_of_mem_edges edge
      have touches : IsMiddle p.val ∨ IsMiddle q.val := by
        by_contra! h
        rcases adjacent with pq | qp
        · exact (offMiddle pq h.1 h.2).notMem_edges_of_isCycle cycle edge
        · have absent :=
            (offMiddle qp h.2 h.1).notMem_edges_of_isCycle cycle
          exact absent (by simpa only [Sym2.eq_swap] using edge)
      exact (mem_edgeSet (H.induce S)).mpr ⟨adjacent.imp liftCover liftCover, touches⟩
    have subWalk : ∀ e, e ∈ walk.edges → e ∈ (H.induce S).edgeSet := Sym2.ind included
    let embed : H.induce S →g H := ⟨Subtype.val, fun h => h⟩
    exact middleForest ((walk.transfer (H.induce S) subWalk).map embed)
      ((cycle.transfer subWalk).map Subtype.val_injective)
  exact ⟨WithLowerSet.ofLowerSet ⁻¹' S, hasseForest_isCategoricalOpen base paths S lower Sforest,
    fun _ _ h => h⟩

private theorem bridge_of_unique_neighbor {V : Type*} {G : SimpleGraph V} {a b : V}
    (ab : G.Adj a b) (only : ∀ p, G.Adj a p → p = b) : G.IsBridge s(a,b) := by
  refine isBridge_iff_forall_walk_mem_edges.mpr (fun path => ?_)
  cases path with
  | nil => exact (ab.ne rfl).elim
  | cons ap tail =>
    rename_i p
    have same := only p ap
    subst p
    exact List.mem_cons_self

/-- Two comparable middle points generate a Hasse forest even if there
are additional cover edges between extrema. -/
theorem middleIncidentHasse_acyclic_of_two_comparable
    {C : Type*} [PartialOrder C] {m n : C}
    (mn : m < n) (only : ∀ z : C, IsMiddle z → z = m ∨ z = n) :
    (middleIncidentHasse C).IsAcyclic := by
  have noCommon {z : C} (outside : ¬ IsMiddle z) (zm : (hasse C).Adj z m) (zn : (hasse C).Adj z n) :
      False := by
    rcases zm with zm | mz <;> rcases zn with zn | nz
    · exact zn.2 zm.lt mn
    · exact (lt_asymm (zm.lt.trans mn) nz.lt)
    · exact outside ⟨fun h => h.not_lt mz.lt, fun h => h.not_lt zn.lt⟩
    · exact mz.2 mn nz.lt
  let H := middleIncidentHasse C
  have terminal {z : C} (outside : ¬ IsMiddle z) (edge : H.Adj z n) : H.IsBridge s(z,n) := by
    apply bridge_of_unique_neighbor edge
    intro q other
    rcases only q (other.2.resolve_left outside) with rfl | rfl
    · exact (noCommon outside other.1 edge.1).elim
    · rfl
  intro z path cycle
  obtain ⟨a, b, used, am, bm⟩ := cycle_has_edge_away_from cycle id Function.injective_id m
  have edge : H.Adj a b := path.adj_of_mem_edges used
  have bridge : H.IsBridge s(a,b) := by
    rcases edge.2 with midA | midB
    · have eq := (only a midA).resolve_left am
      subst a
      have outside : ¬ IsMiddle b := fun h =>
        edge.ne ((only b h).resolve_left bm).symm
      rw [Sym2.eq_swap]
      exact terminal outside edge.symm
    · have eq := (only b midB).resolve_left bm
      subst b
      have outside : ¬ IsMiddle a := fun h =>
        edge.ne ((only a h).resolve_left am)
      exact terminal outside edge
  exact bridge.notMem_edges_of_isCycle cycle used

/-- A connected weak deletion cannot raise ordinary category if its only
possible middle points form a comparable pair. -/
theorem hasCategoricalOpenCover_of_weakDeletion_two_comparable_middle
    {P : Type u} [PartialOrder P] [Finite P]
    (x : P) (weak : IsWeakPoint x) (connected : orderComponentCount P = 1)
    {m n : {z : P // z ≠ x}} (mn : m < n)
    (only : ∀ z : {z : P // z ≠ x}, IsMiddle z → z = m ∨ z = n)
    {k : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) k) :
    HasCategoricalOpenCover (WithLowerSet {z : P // z ≠ x}) k := by
  have conn := (orderComponentCount_delete_weakPoint x weak).trans connected
  have paths := (orderComponentCount_eq_one_iff_connected m).mp conn
  exact (WeakDeletionOrderRetract.identity x).hasCategoricalOpenCover_of_middleIncidentForest
    weak m paths (middleIncidentHasse_acyclic_of_two_comparable mn only) cover

/-- Incomparable middle points give a Hasse forest whenever at most one
vertex is a Hasse neighbor of both. -/
theorem middleIncidentHasse_acyclic_of_two_incomparable_atMostOneCommon
    {C : Type*} [PartialOrder C] {m n : C}
    (mn : ¬ m ≤ n) (nm : ¬ n ≤ m) (only : ∀ z : C, IsMiddle z → z = m ∨ z = n)
    (common : ∀ a b : C, (hasse C).Adj a m → (hasse C).Adj a n →
      (hasse C).Adj b m → (hasse C).Adj b n → a = b) :
    (middleIncidentHasse C).IsAcyclic := by
  classical
  obtain ⟨center, forceCenter⟩ : ∃ center : C, ∀ z : C,
      (hasse C).Adj z m → (hasse C).Adj z n → z = center := by
    by_cases h : ∃ z : C, (hasse C).Adj z m ∧ (hasse C).Adj z n
    · obtain ⟨z, zm, zn⟩ := h
      exact ⟨z, fun p pm pn => common p z pm pn zm zn⟩
    · exact ⟨m, fun p pm pn => (h ⟨p, pm, pn⟩).elim⟩
  let H := middleIncidentHasse C
  have middleNonAdjacent {a b : C} (am : IsMiddle a) (bm : IsMiddle b)
      (edge : (hasse C).Adj a b) : False := by
    rcases only a am with rfl | rfl <;> rcases only b bm with rfl | rfl
    · exact edge.ne rfl
    · exact edge.elim (fun h => mn h.lt.le) (fun h => nm h.lt.le)
    · exact edge.elim (fun h => nm h.lt.le) (fun h => mn h.lt.le)
    · exact edge.ne rfl
  have terminal {a b : C} (aOutside : ¬ IsMiddle a) (aDifferent : a ≠ center)
      (edge : H.Adj a b) : H.IsBridge s(a,b) := by
    apply bridge_of_unique_neighbor edge
    intro q aq
    rcases only q (aq.2.resolve_left aOutside) with rfl | rfl <;>
      rcases only b (edge.2.resolve_left aOutside) with rfl | rfl
    · rfl
    · exact (aDifferent (forceCenter a aq.1 edge.1)).elim
    · exact (aDifferent (forceCenter a edge.1 aq.1)).elim
    · rfl
  intro z path cycle
  obtain ⟨a, b, used, ha, hb⟩ := cycle_has_edge_away_from cycle id Function.injective_id center
  have edge : H.Adj a b := path.adj_of_mem_edges used
  have bridge : H.IsBridge s(a,b) := by
    rcases edge.2 with am | bm
    · rw [Sym2.eq_swap]
      exact terminal (fun bm => middleNonAdjacent am bm edge.1) hb edge.symm
    · exact terminal (fun am => middleNonAdjacent am bm edge.1) ha edge
  exact bridge.notMem_edges_of_isCycle cycle used

/-- An ordinary rise with exactly two possible, distinct middle points
requires them to be incomparable with two distinct common Hasse neighbors. -/
theorem twoMiddle_ordinary_rise_requires_commonHasseNeighbors
    {P : Type u} [PartialOrder P] [Finite P] (x : P) (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {m n : {z : P // z ≠ x}} (mn : m ≠ n)
    (only : ∀ z : {z : P // z ≠ x}, IsMiddle z → z = m ∨ z = n)
    {a b : Nat} (rise : a < b) (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {z : P // z ≠ x}) b) :
    let Q := {z : P // z ≠ x}
    ¬ m ≤ n ∧ ¬ n ≤ m ∧
      ∃ s t : Q, s ≠ t ∧ (hasse Q).Adj s m ∧ (hasse Q).Adj s n ∧
        (hasse Q).Adj t m ∧ (hasse Q).Adj t n := by
  classical
  let Q := {z : P // z ≠ x}
  have conn := (orderComponentCount_delete_weakPoint x weak).trans connected
  have paths := (orderComponentCount_eq_one_iff_connected m).mp conn
  have cyclic : ¬ (middleIncidentHasse Q).IsAcyclic := fun forest =>
    after.2 a rise ((WeakDeletionOrderRetract.identity x).hasCategoricalOpenCover_of_middleIncidentForest
      weak m paths forest before.1)
  have noUp : ¬ m ≤ n := fun le => cyclic (middleIncidentHasse_acyclic_of_two_comparable
    (lt_of_le_of_ne le mn) only)
  have noDown : ¬ n ≤ m := fun le => cyclic (middleIncidentHasse_acyclic_of_two_comparable
    (lt_of_le_of_ne le mn.symm) (fun z hz => (only z hz).symm))
  refine ⟨noUp, noDown, ?_⟩
  by_contra absent
  apply cyclic (middleIncidentHasse_acyclic_of_two_incomparable_atMostOneCommon noUp noDown only ?_)
  intro p q pm pn qm qn
  by_contra different
  exact absent ⟨p, q, different, pm, pn, qm, qn⟩

#print axioms WeakDeletionOrderRetract.hasCategoricalOpenCover_of_middleIncidentForest
#print axioms middleIncidentHasse_acyclic_of_two_comparable
#print axioms hasCategoricalOpenCover_of_weakDeletion_two_comparable_middle
#print axioms middleIncidentHasse_acyclic_of_two_incomparable_atMostOneCommon
#print axioms twoMiddle_ordinary_rise_requires_commonHasseNeighbors

end FiniteTopology
