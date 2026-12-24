module

public import Batteries.Tactic.OpenPrivate
public import FiniteTopologyLSTwoMiddleCoreCone
public import FiniteTopologyLSHasseOrderComponents
public import FiniteTopologyLSTwoMiddleUnfilledUpperSquare
public import FiniteTopologyLSTwoMiddleOctahedralObstruction
public import FiniteTopologyLSOneMiddleHasseForestCriterion
import all FiniteTopologyLSOneMiddleHasseForestCriterion
public import FiniteTopologyLSSubdivisionCover

@[expose] public section

/-! For at most two intermediate points, the bridge test, the two
opposite-bound tests, and the octahedral test decide categorical charts. -/

namespace FiniteTopology

open Set Topology ContinuousMap SimpleGraph ObstructionStructure
open private exposed_chart_edge_isBridge from FiniteTopologyLSOneMiddleHasseForestCriterion

universe u

/-- The finite graph and square conditions on a lower chart. The square
tests apply only when the two centers lie in the chart and are incomparable. -/
def TwoMiddleChartConditions {P : Type u} [PartialOrder P] (S : Set P) (p q : P) : Prop :=
  (∀ ⦃a b : S⦄, (hasse S).Adj a b →
      a.val ≠ p → a.val ≠ q → b.val ≠ p → b.val ≠ q → (hasse S).IsBridge s(a,b)) ∧
    (p ∈ S → q ∈ S → ¬ p ≤ q → ¬ q ≤ p → TwoMiddleSquareConditions S p q)

/-- On a finite order with at most two intermediate points, a categorical
lower open satisfies all bridge and square conditions. -/
theorem twoMiddleChartConditions_of_categoricalOpen
    {P : Type u} [PartialOrder P] [Finite P] (p q : P)
    (only : ∀ y, IsMiddle y → y = p ∨ y = q)
    (S : Set P) (lower : IsLowerSet S)
    (categorical : IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S)) :
    TwoMiddleChartConditions S p q := by
  classical
  have exposed {a b : S} (ab : a ⋖ b) (ap : a.val ≠ p) (aq : a.val ≠ q)
      (bp : b.val ≠ p) (bq : b.val ≠ q) : (hasse S).IsBridge s(a,b) := by
    have lt : a.val < b.val := ab.lt
    have minimum : IsMin a.val := by
      by_contra h
      exact (only _ ⟨h,lt.not_isMax⟩).elim ap aq
    have maximum : IsMax b.val := by
      by_contra h
      exact (only _ ⟨lt.not_isMin,h⟩).elim bp bq
    exact exposed_chart_edge_isBridge lower ab minimum maximum categorical
  constructor
  · intro a b ab ap aq bp bq
    rcases ab with ab | ba
    · exact exposed ab ap aq bp bq
    · rw [Sym2.eq_swap]
      exact exposed ba bp bq ap aq
  · intro inP inQ pq qp
    have apart : p ≠ q := fun eq => pq eq.le
    have dim (a b c d : P) (ab : a < b) (bc : b < c) (cd : c < d) : False := by
      rcases only b ⟨ab.not_isMin,bc.not_isMax⟩ with bp | bq <;>
        rcases only c ⟨bc.not_isMin,cd.not_isMax⟩ with cp | cq
      · exact (lt_irrefl p) (by simpa only [bp,cp] using bc)
      · exact pq (bp ▸ cq ▸ bc.le)
      · exact qp (bq ▸ cp ▸ bc.le)
      · exact (lt_irrefl q) (by simpa only [bq,cq] using bc)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨l,r,_,_,lr,lp,lq,rp,rq⟩
      apply Classical.byContradiction
      intro none
      have lMin : IsMin l := by
        apply Classical.byContradiction
        intro h
        exact (only l ⟨h,lp.not_isMax⟩).elim lp.ne lq.ne
      exact not_categoricalOpen_of_unfilled_lower_square lMin lr only
        (fun x px qx => none ⟨x,px,qx⟩) lp lq.le rp.le rq.le inP inQ categorical
    · rintro ⟨r,s,inR,inS,rs,pr,qr,ps,qs⟩
      apply Classical.byContradiction
      intro none
      exact not_categoricalOpen_of_unfilled_upper_square rs only
        (fun x xp xq => none ⟨x,xp,xq⟩) pr qr.le ps.le qs.le inR inS categorical
    · rintro ⟨l,r,_,_,lr,lp,lq,rp,rq⟩ ⟨u,v,inU,inV,uv,pu,qu,pv,qv⟩
      exact not_categoricalOpen_of_octahedral_interval dim lr apart uv
        lp lq rp rq pu pv qu qv inU inV categorical

/-- A connected finite ambient order is categorical on a lower chart
exactly when the chart satisfies the graph and square conditions. -/
theorem categoricalOpen_iff_twoMiddleChartConditions
    {P : Type u} [PartialOrder P] [Finite P] (base p q : P)
    (paths : ∀ x, (comparabilitySetoid P).r x base)
    (only : ∀ y, IsMiddle y → y = p ∨ y = q)
    (S : Set P) (lower : IsLowerSet S) :
    IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S) ↔ TwoMiddleChartConditions S p q := by
  refine ⟨twoMiddleChartConditions_of_categoricalOpen p q only S lower, ?_⟩
  rintro ⟨bridges,squares⟩
  let f : S →o P := ⟨Subtype.val, fun _ _ le => le⟩
  let cst : S →o P := OrderHom.const S base
  have fence : Relation.EqvGen (· ≤ ·) f cst := by
    apply orderHom_eqvGen_le_of_components
    intro c
    apply lowerSet_homotopic_iff_eqvGen_le.mp
    let e : OrderComponentCarrier c ↪o P :=
      ⟨⟨fun z => z.val.val, fun _ _ eq => Subtype.ext (Subtype.ext eq)⟩, fun {_ _} => Iff.rfl⟩
    apply orderEmbedding_homotopic_const_of_twoMiddleSquareConditions
      (hasse_orderComponentCarrier_connected c) e base p q paths S (fun z => z.val.property)
      squares
    intro a b ab ap aq bp bq
    exact isBridge_hasse_orderComponentCarrier c ab
      (bridges ((hasseOrderComponentCarrierHom c).map_rel ab) ap aq bp bq)
  let U := WithLowerSet.ofLowerSet ⁻¹' S
  letI : PartialOrder (WithLowerSet P) := inferInstanceAs (PartialOrder P)
  let land : U →o S :=
    ⟨fun x => ⟨WithLowerSet.ofLowerSet x.val, x.property⟩, fun _ _ le => le⟩
  let enter := (WithLowerSet.map land).comp (liftLowerSubspace U)
  exact ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ le mem => lower le mem),
    WithLowerSet.toLowerSet base, (Homotopic.refl enter).hcomp
      (lowerSet_homotopic_iff_eqvGen_le.mpr fence)⟩

#print axioms twoMiddleChartConditions_of_categoricalOpen
#print axioms categoricalOpen_iff_twoMiddleChartConditions

end FiniteTopology