module

public import FiniteTopologyLSPrimeCoverColouring
public import FiniteTopologyLSBinaryTwoCocycle
public import FiniteTopologyLSCupSquare
public import FiniteTopologyR139ExposedEdgeCycle
public import FiniteTopologyLSStable
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest
public import FiniteTopologyObstructionStructure
public import FiniteTopologySharpThreeGraph

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 18000

namespace FiniteTopology.BinaryOneCocycle
open Set Topology ContinuousMap
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
private def exactOn (a : BinaryOneCocycle Q) (f : P →o Q) : Prop :=
  ∃ b : P → ZMod 2, ∀ ⦃x y : P⦄, x ≤ y → a.weight (f x) (f y) = b x + b y

private theorem exactOn_iff_of_le (a : BinaryOneCocycle Q) {f g : P →o Q} (fg : f ≤ g) :
    a.exactOn f ↔ a.exactOn g := by
  have prism {x y : P} (xy : x ≤ y) :
      a.weight (g x) (g y) = a.weight (f x) (f y) + (a.weight (f x) (g x) + a.weight (f y) (g y)) := by
    have h := a.triangle (fg x) (g.monotone xy)
    have h' := a.triangle (f.monotone xy) (fg y)
    linear_combination h - h' - add_self_zero (a.weight (f x) (g x))
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun x => b x + a.weight (f x) (g x), fun x y xy => ?_⟩
    linear_combination prism xy + hb xy
  · rintro ⟨b, hb⟩
    refine ⟨fun x => b x + a.weight (f x) (g x), fun x y xy => ?_⟩
    linear_combination -(prism xy) + hb xy -
      add_self_zero (a.weight (f x) (g x)) - add_self_zero (a.weight (f y) (g y))

end FiniteTopology.BinaryOneCocycle

namespace FiniteTopology
open Set Topology SimpleGraph ObstructionStructure
universe u v
/-- An edge detected by a vertex potential and no other edge is a bridge. -/
theorem isBridge_of_potential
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
theorem cycle_has_edge_away_from {V A : Type*} {G : SimpleGraph V} {u : V}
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

end FiniteTopology

#print axioms FiniteTopology.hasCategoricalOpenCover_iff_primeColouring

/- Original module FiniteTopologyLSTwoMiddleOctahedralObstruction -/
/-! The full two-by-two-by-two interval has a degree-two relative obstruction
inside any ambient finite order with no four-element chain. -/
namespace FiniteTopology

open Topology

private noncomputable def strictTriangleCocycle
    {P : Type*} [PartialOrder P] {a m b : P} (am : a < m) (mb : m < b)
    (dimension : ∀ w x y z : P, w < x → x < y → y < z → False) : BinaryTwoCocycle P := by
  classical
  let weight (x y z : P) : ZMod 2 := if x = a ∧ y = m ∧ z = b then 1 else 0
  have dl (x y : P) : weight x x y = 0 := by
    apply if_neg
    rintro ⟨xa,xm,_⟩
    exact am.ne (xa.symm.trans xm)
  have dr (x y : P) : weight x y y = 0 := by
    apply if_neg
    rintro ⟨_,ym,yb⟩
    exact mb.ne (ym.symm.trans yb)
  have twice : ∀ x : ZMod 2, x + x = 0 := by decide +kernel
  refine ⟨weight,dl,dr,?_⟩
  intro w x y z wx xy yz
  rcases lt_or_eq_of_le wx with wx | rfl
  · rcases lt_or_eq_of_le xy with xy | rfl
    · rcases lt_or_eq_of_le yz with yz | rfl
      · exact (dimension w x y z wx xy yz).elim
      · rw [dr,dr,zero_add,zero_add,twice]
    · rw [dl,dr,zero_add,twice,zero_add]
  · rw [dl,dl,twice,zero_add,zero_add]

/-- A categorical open cannot contain the two top vertices of an
octahedral suborder when the ambient order has no four-element chain. -/
theorem not_categoricalOpen_of_octahedral_interval
    {P : Type*} [PartialOrder P] [Finite P]
    (dimension : ∀ w x y z : P, w < x → x < y → y < z → False)
    {l r p q u v : P} (lr : l ≠ r) (pq : p ≠ q) (uv : u ≠ v)
    (lp : l < p) (lq : l < q) (rp : r < p) (rq : r < q)
    (pu : p < u) (pv : p < v) (qu : q < u) (qv : q < v)
    {U : Set (WithLowerSet P)} (hu : WithLowerSet.toLowerSet u ∈ U)
    (hv : WithLowerSet.toLowerSet v ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  intro categorical
  let c := strictTriangleCocycle lp pu dimension
  let pieces : List (OrderTriangle P) :=
    [⟨l,p,u,lp,pu⟩,⟨l,p,v,lp,pv⟩,⟨l,q,u,lq,qu⟩,⟨l,q,v,lq,qv⟩,
      ⟨r,p,u,rp,pu⟩,⟨r,p,v,rp,pv⟩,⟨r,q,u,rq,qu⟩,⟨r,q,v,rq,qv⟩]
  have inOpen : ∀ t ∈ pieces, WithLowerSet.toLowerSet t.last ∈ U := by
    intro t hit
    simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with h | h | h | h | h | h | h | h <;> subst t <;> assumption
  have twice : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
  have cycle (b : P → P → ZMod 2) : (pieces.map fun t => t.boundaryEval b).sum = 0 := by
    simp only [pieces,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,
      OrderTriangle.boundaryEval]
    calc
      _ = (b l p + b l p) + (b l q + b l q) + (b r p + b r p) + (b r q + b r q) +
          (b l u + b l u) + (b l v + b l v) + (b r u + b r u) + (b r v + b r v) +
          (b p u + b p u) + (b p v + b p v) + (b q u + b q u) + (b q v + b q v) := by ac_rfl
      _ = 0 := by simp only [twice,add_zero]
  have value := c.cycle_pairing_zero_of_categoricalOpen categorical pieces cycle inOpen
  have one : c.weight l p u = 1 := by
    change (if l = l ∧ p = p ∧ u = u then (1 : ZMod 2) else 0) = 1
    simp
  have zero {a m b : P} (distinct : ¬ (a = l ∧ m = p ∧ b = u)) :
      c.weight a m b = 0 := by
    change (if a = l ∧ m = p ∧ b = u then (1 : ZMod 2) else 0) = 0
    exact if_neg distinct
  have z1 : c.weight l p v = 0 := zero (by simp [uv.symm])
  have z2 : c.weight l q u = 0 := zero (by simp [pq.symm])
  have z3 : c.weight l q v = 0 := zero (by simp [pq.symm])
  have z4 : c.weight r p u = 0 := zero (by simp [lr.symm])
  have z5 : c.weight r p v = 0 := zero (by simp [lr.symm])
  have z6 : c.weight r q u = 0 := zero (by simp [lr.symm])
  have z7 : c.weight r q v = 0 := zero (by simp [lr.symm])
  simp only [pieces,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,one,z1,z2,z3,z4,z5,z6,z7,
    add_zero,one_ne_zero] at value

#print axioms not_categoricalOpen_of_octahedral_interval

end FiniteTopology

/- Original module FiniteTopologyLSOneMiddleHasseForestCriterion -/
/-! Finite orders with one intermediate point have a graph-theoretic
criterion for categorical charts and minimum ordinary covers. -/

namespace FiniteTopology

open Set Topology SimpleGraph ObstructionStructure

/-- An exposed covering edge in a categorical chart is a bridge. -/
theorem exposed_chart_edge_isBridge
    {P : Type*} [PartialOrder P] [Finite P] {S : Set P}
    (lower : IsLowerSet S) {x y : S} (edge : x ⋖ y)
    (minimal : IsMin x.val) (maximal : IsMax y.val)
    (categorical : IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S)) :
    (hasse S).IsBridge s(x,y) := by
  classical
  have cov : x.val ⋖ y.val :=
    ⟨edge.lt,fun z xz zy => @edge.2 ⟨z,lower zy.le y.property⟩ xz zy⟩
  obtain ⟨c,formula⟩ := exists_free_edge_characteristic_cocycle minimal maximal cov.lt
    (fun _ h => cov.2 h.1 h.2)
  obtain ⟨potential,exactOn⟩ := c.exact_on_categoricalOpen categorical
  let p (z : S) := potential z.val
  have weight {a b : S} (ab : a ≤ b) :
      freeEdgeWeight x.val y.val a.val b.val = p a + p b := by
    simpa only [formula] using exactOn ab a.property b.property
  have selfZero (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have different : p x ≠ p y := by
    intro eq
    have one := weight edge.lt.le
    rw [eq,selfZero] at one
    simp [freeEdgeWeight] at one
  refine isBridge_of_potential (G := hasse S) (Or.inl edge) p different ?_
  have equal {a b : S} (ab : a ≤ b) (avoid : s(x,y) ≠ s(a,b)) : p a = p b := by
    have away : ¬ (a.val = x.val ∧ b.val = y.val) := by
      rintro ⟨ax,by'⟩
      exact avoid (by rw [show a = x from Subtype.ext ax,show b = y from Subtype.ext by'])
    have zero := weight ab
    simp only [freeEdgeWeight,if_neg away] at zero
    have h := congrArg (fun z : ZMod 2 => z + p b) zero
    simpa only [zero_add,add_assoc,selfZero,add_zero] using h.symm
  intro a b adj avoid
  rcases adj with ab | ba
  · exact equal ab.lt.le avoid
  · exact (equal ba.lt.le (by simpa only [Sym2.eq_swap] using avoid)).symm

/-- In a finite order with at most one intermediate point, the Hasse graph
of any categorical lower chart is a forest. -/
theorem hasseForest_of_categoricalOpen_of_unique_middle
    {P : Type*} [PartialOrder P] [Finite P] (m : P)
    (only : ∀ y, IsMiddle y → y = m)
    (S : Set P) (lower : IsLowerSet S)
    (categorical : IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S)) :
    (hasse S).IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_bridges_away_from_ambient_vertex (S := S) (H := hasse S) m ?_
  have forward {a b : S} (ab : a ⋖ b) (am : a.val ≠ m) (bm : b.val ≠ m) :
      (hasse S).IsBridge s(a,b) := by
    have minA : IsMin a.val := by
      by_contra h
      exact am (only a.val ⟨h,fun mx => mx.not_lt ab.lt⟩)
    have maxB : IsMax b.val := by
      by_contra h
      exact bm (only b.val ⟨fun mn => mn.not_lt ab.lt,h⟩)
    exact exposed_chart_edge_isBridge lower ab minA maxB categorical
  intro a b adj am bm
  rcases adj with ab | ba
  · exact forward ab am bm
  · rw [Sym2.eq_swap]
    exact forward ba bm am

/-- Categorical lower charts in a connected finite order with at most one
intermediate point are precisely the lower charts with acyclic Hasse graph. -/
theorem categoricalOpen_iff_hasseForest_of_unique_middle
    {P : Type*} [PartialOrder P] [Finite P] (base : P)
    (connected : ∀ p, (comparabilitySetoid P).r p base)
    (m : P) (only : ∀ y, IsMiddle y → y = m)
    (S : Set P) (lower : IsLowerSet S) :
    IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S) ↔ (hasse S).IsAcyclic :=
  ⟨hasseForest_of_categoricalOpen_of_unique_middle m only S lower,
    hasseForest_isCategoricalOpen base connected S lower⟩

/-- Computing ordinary covers on this class reduces to assigning maxima
to colours and testing the corresponding Hasse graphs for cycles. -/
theorem hasCategoricalOpenCover_iff_primeHasseForests_of_unique_middle
    {P : Type*} [PartialOrder P] [Fintype P] (base : P)
    (connected : ∀ p, (comparabilitySetoid P).r p base)
    (m : P) (only : ∀ y, IsMiddle y → y = m) (k : Nat) :
    HasCategoricalOpenCover (WithLowerSet P) k ↔
      ∃ colour : (maxima P) → Fin k, ∀ i : Fin k,
        (hasse {x : P | ∃ a : (maxima P), colour a = i ∧ x ≤ a.val}).IsAcyclic := by
  have chart (colour : (maxima P) → Fin k) (i : Fin k) :=
    categoricalOpen_iff_hasseForest_of_unique_middle base connected m only
      {x : P | ∃ a : (maxima P), colour a = i ∧ x ≤ a.val}
      (fun _ _ xy ⟨a,ha,hy⟩ => ⟨a,ha,xy.trans hy⟩)
  rw [hasCategoricalOpenCover_iff_primeColouring]
  constructor
  · rintro ⟨colour,h⟩
    exact ⟨colour,fun i => (chart colour i).mp (h i)⟩
  · rintro ⟨colour,h⟩
    exact ⟨colour,fun i => (chart colour i).mpr (h i)⟩

#print axioms hasseForest_of_categoricalOpen_of_unique_middle
#print axioms categoricalOpen_iff_hasseForest_of_unique_middle
#print axioms hasCategoricalOpenCover_iff_primeHasseForests_of_unique_middle

end FiniteTopology

/- Original module FiniteTopologyLSTwoMiddleUnfilledSquare -/
/-! A binary cocycle detects the lower square between two intermediate
points if they have no common upper bound. -/

namespace FiniteTopology

open Topology ObstructionStructure

noncomputable def lowerSquareCocycle
    {P : Type*} [PartialOrder P] {l p q : P}
    (minimal : IsMin l) (lp : l < p)
    (middle : ∀ y, IsMiddle y → y = p ∨ y = q)
    (separated : ∀ y : P, p ≤ y → ¬ q ≤ y) : BinaryOneCocycle P := by
  classical
  let weight (x y : P) : ZMod 2 := if x = l ∧ p ≤ y then 1 else 0
  have diagonal (x : P) : weight x x = 0 := by
    apply if_neg
    rintro ⟨rfl,contrary⟩
    exact (not_le_of_gt lp) contrary
  refine ⟨weight,?_⟩
  intro x y z xy yz
  rcases lt_or_eq_of_le xy with xy | rfl
  · rcases lt_or_eq_of_le yz with yz | rfl
    · have yNe : y ≠ l := fun h => minimal.not_lt (h ▸ xy)
      have coneCross : p ≤ y ↔ p ≤ z := by
        refine ⟨fun h => h.trans yz.le,fun h => ?_⟩
        have intermediate : IsMiddle y := ⟨fun m => m.not_lt xy,fun m => m.not_lt yz⟩
        rcases middle y intermediate with rfl | rfl
        · exact le_rfl
        · exact (separated z h yz.le).elim
      simp only [weight,yNe,false_and,ite_false,add_zero,coneCross]
    · rw [diagonal,add_zero]
  · rw [diagonal,zero_add]

/-- The two intermediary points of an unfilled lower square cannot lie
in a common ambient categorical open. -/
theorem not_categoricalOpen_of_unfilled_lower_square
    {P : Type*} [PartialOrder P] [Finite P] {l r p q : P}
    (minimal : IsMin l) (distinct : l ≠ r)
    (middle : ∀ y, IsMiddle y → y = p ∨ y = q)
    (separated : ∀ y : P, p ≤ y → ¬ q ≤ y)
    (lp : l < p) (lq : l ≤ q) (rp : r ≤ p) (rq : r ≤ q)
    {U : Set (WithLowerSet P)} (hp : WithLowerSet.toLowerSet p ∈ U)
    (hq : WithLowerSet.toLowerSet q ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  intro categorical
  let c := lowerSquareCocycle minimal lp middle separated
  have paired := c.hexagon_pairing_zero_of_categoricalOpen categorical
    (x := l) (y := r) (z := l) hp hq hp lp.le lq rq rp lp.le lp.le
  change
    (if l = l ∧ p ≤ p then (1 : ZMod 2) else 0) +
    (if l = l ∧ p ≤ q then 1 else 0) +
    (if r = l ∧ p ≤ q then 1 else 0) +
    (if r = l ∧ p ≤ p then 1 else 0) +
    (if l = l ∧ p ≤ p then 1 else 0) +
    (if l = l ∧ p ≤ p then 1 else 0) = 0 at paired
  have notLe : ¬ p ≤ q := fun h => separated q h le_rfl
  simp only [notLe,distinct.symm,le_refl,true_and,false_and,ite_true,ite_false,add_zero] at paired
  exact (by decide +kernel : ¬ (1 + 1 + 1 : ZMod 2) = 0) paired

#print axioms not_categoricalOpen_of_unfilled_lower_square

end FiniteTopology

/- Original module FiniteTopologyLSTwoMiddleUnfilledUpperSquare -/
/-! The order-dual square gives an obstruction on the original lower-set
topology. Only its cochain is transported through order duality. -/

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure

universe u v

namespace BinaryOneCocycle

/-- A binary cocycle pulled back along a nullhomotopic finite-domain
order map is a coboundary. -/
theorem exact_on_orderHom_homotopic_const
    {D : Type v} [PartialOrder D] [Finite D] {P : Type u} [PartialOrder P]
    (a : BinaryOneCocycle P) (f : D →o P) (base : P)
    (hom : (WithLowerSet.map f).Homotopic (WithLowerSet.map (OrderHom.const D base))) :
    ∃ b : D → ZMod 2, ∀ ⦃x y : D⦄, x ≤ y → a.weight (f x) (f y) = b x + b y := by
  have invariant {g h : D →o P} (fence : Relation.EqvGen (· ≤ ·) g h) :
      BinaryOneCocycle.exactOn a g ↔ BinaryOneCocycle.exactOn a h := by
    induction fence with
    | rel _ _ le => exact BinaryOneCocycle.exactOn_iff_of_le a le
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first last => exact first.trans last
  have constant : BinaryOneCocycle.exactOn a (OrderHom.const D base) := ⟨fun _ => 0, fun _ _ _ => by simp⟩
  exact (invariant (lowerSet_homotopic_iff_eqvGen_le.mp hom)).mpr constant

end BinaryOneCocycle

private noncomputable def upperSquareCocycle
    {P : Type u} [PartialOrder P] {p q r : P}
    (maximal : IsMax r) (pr : p < r)
    (middle : ∀ y, IsMiddle y → y = p ∨ y = q)
    (separated : ∀ y : P, y ≤ p → ¬ y ≤ q) : BinaryOneCocycle P := by
  let dual := lowerSquareCocycle (P := Pᵒᵈ) (l := OrderDual.toDual r)
    (p := OrderDual.toDual p) (q := OrderDual.toDual q) maximal.toDual pr
    (fun y h => middle (OrderDual.ofDual y)
      ⟨fun min => h.2 min.toDual, fun max => h.1 max.toDual⟩)
    (fun y => separated (OrderDual.ofDual y))
  refine ⟨fun x y => dual.weight (OrderDual.toDual y) (OrderDual.toDual x),
    fun {x y z} xy yz => ?_⟩
  exact (add_comm _ _).trans (dual.triangle yz xy)

/-- A subset containing an upper square without an ambient common lower
bound for its two intermediate vertices has non-nullhomotopic inclusion. -/
theorem not_homotopic_orderInclusion_const_of_unfilled_upper_square
    {P : Type u} [PartialOrder P] [Finite P] {p q r s : P}
    (distinct : r ≠ s) (middle : ∀ y, IsMiddle y → y = p ∨ y = q)
    (separated : ∀ y : P, y ≤ p → ¬ y ≤ q)
    (pr : p < r) (qr : q ≤ r) (ps : p ≤ s) (qs : q ≤ s)
    {S : Set P} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S) (base : P) :
    ¬ (WithLowerSet.map (⟨Subtype.val, fun _ _ le => le⟩ : S →o P)).Homotopic
      (WithLowerSet.map (OrderHom.const S base)) := by
  classical
  intro null
  have maximal : IsMax r := by
    by_contra notMax
    rcases middle r ⟨pr.not_isMin, notMax⟩ with rp | rq
    · exact pr.ne rp.symm
    · exact separated p le_rfl (rq ▸ pr.le)
  let a := upperSquareCocycle maximal pr middle separated
  let incl : S →o P := ⟨Subtype.val, fun _ _ le => le⟩
  obtain ⟨b, potential⟩ := a.exact_on_orderHom_homotopic_const incl base null
  let pp : S := ⟨p, hp⟩
  let qq : S := ⟨q, hq⟩
  let rr : S := ⟨r, hr⟩
  let ss : S := ⟨s, hs⟩
  have sum : a.weight p r + a.weight q r + a.weight p s + a.weight q s = 0 := by
    have hpr : a.weight p r = b pp + b rr := potential (show pp ≤ rr from pr.le)
    have hqr : a.weight q r = b qq + b rr := potential (show qq ≤ rr from qr)
    have hps : a.weight p s = b pp + b ss := potential (show pp ≤ ss from ps)
    have hqs : a.weight q s = b qq + b ss := potential (show qq ≤ ss from qs)
    have double : ∀ z : ZMod 2, z + z = 0 := by decide +kernel
    rw [hpr, hqr, hps, hqs]
    calc _ = (b pp + b pp) + (b qq + b qq) + (b rr + b rr) + (b ss + b ss) := by ac_rfl
      _ = 0 := by simp only [double, zero_add]
  change (if r = r ∧ p ≤ p then (1 : ZMod 2) else 0) +
    (if r = r ∧ q ≤ p then 1 else 0) + (if s = r ∧ p ≤ p then 1 else 0) +
    (if s = r ∧ q ≤ p then 1 else 0) = 0 at sum
  have notLe : ¬ q ≤ p := fun h => separated q h le_rfl
  simp only [notLe, distinct.symm, le_refl, true_and, false_and, ite_true, ite_false, add_zero] at sum
  exact (by decide +kernel : ¬ (1 : ZMod 2) = 0) sum

/-- The obstruction applies directly to inclusion from the subspace
topology on a set containing all four vertices. -/
theorem not_homotopic_inclusion_const_of_unfilled_upper_square
    {P : Type u} [PartialOrder P] [Finite P] {p q r s : P}
    (distinct : r ≠ s) (middle : ∀ y, IsMiddle y → y = p ∨ y = q)
    (separated : ∀ y : P, y ≤ p → ¬ y ≤ q)
    (pr : p < r) (qr : q ≤ r) (ps : p ≤ s) (qs : q ≤ s)
    {U : Set (WithLowerSet P)}
    (hp : WithLowerSet.toLowerSet p ∈ U) (hq : WithLowerSet.toLowerSet q ∈ U)
    (hr : WithLowerSet.toLowerSet r ∈ U) (hs : WithLowerSet.toLowerSet s ∈ U)
    (base : WithLowerSet P) :
    ¬ (⟨Subtype.val, continuous_subtype_val⟩ : C(U, WithLowerSet P)).Homotopic
      (ContinuousMap.const U base) := by
  intro null
  let S : Set P := WithLowerSet.toLowerSet ⁻¹' U
  let incl : S →o P := ⟨Subtype.val, fun _ _ le => le⟩
  let restr : C(WithLowerSet S, U) :=
    ⟨fun t => ⟨WithLowerSet.map incl t, (WithLowerSet.ofLowerSet t).property⟩,
      (WithLowerSet.map incl).continuous.subtype_mk _⟩
  exact not_homotopic_orderInclusion_const_of_unfilled_upper_square distinct middle separated
    pr qr ps qs (S := S) hp hq hr hs (WithLowerSet.ofLowerSet base)
    ((Homotopic.refl restr).hcomp null)

/-- A categorical open cannot contain both common upper neighbors
when the two intermediate points have no ambient common lower bound. -/
theorem not_categoricalOpen_of_unfilled_upper_square
    {P : Type u} [PartialOrder P] [Finite P] {p q r s : P}
    (distinct : r ≠ s) (middle : ∀ y, IsMiddle y → y = p ∨ y = q)
    (separated : ∀ y : P, y ≤ p → ¬ y ≤ q)
    (pr : p < r) (qr : q ≤ r) (ps : p ≤ s) (qs : q ≤ s)
    {U : Set (WithLowerSet P)} (hr : WithLowerSet.toLowerSet r ∈ U)
    (hs : WithLowerSet.toLowerSet s ∈ U) : ¬ IsCategoricalOpen U := by
  rintro ⟨openU, base, null⟩
  have lower := Topology.IsLowerSet.isOpen_iff_isLowerSet.mp openU
  exact not_homotopic_inclusion_const_of_unfilled_upper_square distinct middle separated
    pr qr ps qs (lower pr.le hr) (lower qr hr) hr hs base null

#print axioms BinaryOneCocycle.exact_on_orderHom_homotopic_const
#print axioms not_homotopic_orderInclusion_const_of_unfilled_upper_square
#print axioms not_homotopic_inclusion_const_of_unfilled_upper_square
#print axioms not_categoricalOpen_of_unfilled_upper_square

end FiniteTopology
