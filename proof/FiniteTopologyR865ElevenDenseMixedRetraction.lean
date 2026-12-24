module

public import FiniteTopologyLSWeakDeletionFirstMixedCocycleColouring
public import FiniteTopologyLSFirstSubdivisionHeightOneEdgeBound
public import FiniteTopologyLSCupSquareSubdivision

@[expose] public section

namespace FiniteTopology.R865ElevenDenseMixedRetraction

open Topology
set_option maxRecDepth 12000

def strictEdgeRoster (n : Nat) (r : Rows) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => strict r e.1.val e.2.val = true

/-- Check height at most one and a strict edge count above the two-cover bound. -/
def denseHeightOneCheck (n : Nat) (r : Rows) : Bool :=
  decide (0 < n) &&
    (decide (∀ x y z : Fin n, strict r x.val y.val = true → strict r y.val z.val = false) &&
      decide (2 * (n - 1) < (strictEdgeRoster n r).card))

private def strictEdgeEquiv {n : Nat} {r : Rows} (order : StrictOrder n r) :
    StrictEdge (CategoryOrder order) ≃ strictEdgeRoster n r where
  toFun e := ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩⟩
  invFun e := ⟨e.val, (Finset.mem_filter.mp e.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def cocycleOfStrictEdgeWeights {P : Type*} [PartialOrder P]
    (height : HeightLEOne P) (edgeWeights : StrictEdge P → ZMod 2) : BinaryOneCocycle P := by
  classical
  let weight (x y : P) : ZMod 2 :=
    if h : x < y then edgeWeights ⟨(x, y), h⟩ else 0
  have diagonal (x : P) : weight x x = 0 := dif_neg (lt_irrefl _)
  refine ⟨weight, fun {x y z} xy yz => ?_⟩
  rcases lt_or_eq_of_le xy with strict | rfl
  · rcases lt_or_eq_of_le yz with strict' | rfl
    · exact (height strict strict').elim
    · rw [diagonal, add_zero]
  · rw [diagonal, zero_add]

private theorem cocycleOfStrictEdgeWeights_apply {P : Type*} [PartialOrder P]
    (height : HeightLEOne P) (edgeWeights : StrictEdge P → ZMod 2) (e : StrictEdge P) :
    (cocycleOfStrictEdgeWeights height edgeWeights).weight e.val.1 e.val.2 = edgeWeights e := by
  classical
  change (if h : e.val.1 < e.val.2 then edgeWeights ⟨(e.val.1, e.val.2), h⟩ else 0) =
    edgeWeights e
  rw [dif_pos e.property]

/-- At height at most one, a first mixed cocycle colouring bounds the number of strict edges by twice the number of
vertices minus two. Every edge weighting must arise from two binary
vertex potentials, each normalized at one chosen vertex. -/
theorem strictEdge_card_le_of_firstMixedCocycleColouring
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (base : P) (height : HeightLEOne P)
    (coloured : HasFirstMixedCocycleColouring P) :
    Nat.card (StrictEdge P) ≤ 2 * (Fintype.card P - 1) := by
  classical
  let E := StrictEdge P
  let V := {x : P // x ≠ base}
  obtain ⟨colour, potentials, _⟩ := coloured
  let colourEdge (e : E) := colour (edgeFace e.property.le)
  let extend (h : V → ZMod 2) (x : P) :=
    if diff : x ≠ base then h ⟨x, diff⟩ else 0
  let eval (f : Fin 2 → V → ZMod 2) (e : E) : ZMod 2 :=
    extend (f (colourEdge e)) e.val.1 + extend (f (colourEdge e)) e.val.2
  have onto : Function.Surjective eval := by
    intro weights
    let c := cocycleOfStrictEdgeWeights height weights
    obtain ⟨potential, exactEdges⟩ := potentials c
    let norm (i : Fin 2) (x : V) : ZMod 2 := potential i x.val + potential i base
    have extended (i : Fin 2) (x : P) :
        extend (norm i) x = potential i x + potential i base := by
      by_cases different : x ≠ base
      · exact dif_pos different
      · have same : x = base := not_ne_iff.mp different
        subst x
        simp only [extend,dif_neg (not_not_intro rfl),BinaryOneCocycle.add_self_zero]
    refine ⟨norm, ?_⟩
    funext e
    have left : e.val.1 ∈ (edgeFace e.property.le).val := by
      simp [edgeFace]
    have right : e.val.2 ∈ (edgeFace e.property.le).val := by
      simp [edgeFace]
    change extend (norm (colourEdge e)) e.val.1 + extend (norm (colourEdge e)) e.val.2 = weights e
    rw [extended, extended, add_add_add_comm, BinaryOneCocycle.add_self_zero, add_zero]
    exact (exactEdges (edgeFace e.property.le) left right e.property).symm.trans
      (cocycleOfStrictEdgeWeights_apply height weights e)
  letI : Fintype E := Fintype.ofFinite E
  have cardV : Fintype.card V = Fintype.card P - 1 := by
    simp [V, Fintype.card_subtype_compl]
  have cards := Fintype.card_le_of_surjective eval onto
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, cardV] at cards
  rw [← pow_mul] at cards
  have bound := (pow_le_pow_iff_right₀ (by decide : (1 : Nat) < 2)).mp cards
  simpa only [E, Nat.card_eq_fintype_card, Nat.mul_comm] using bound

/-- A height-one order above the strict edge bound has no first mixed cocycle colouring. -/
theorem no_firstMixedCocycleColouring_of_denseHeightOneCheck {n : Nat} {r : Rows} (order : StrictOrder n r)
    (checked : denseHeightOneCheck n r = true) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  letI : Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))
  letI : DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))
  obtain ⟨positive, tail⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨shallow, count⟩ := Bool.and_eq_true_iff.mp tail
  have height : HeightLEOne (CategoryOrder order) := by
    intro x y z lower upper
    have missing := of_decide_eq_true shallow x y z lower
    change strict r (show Fin n from y).val (show Fin n from z).val = true at upper
    simp [missing] at upper
  have point : CategoryOrder order := (⟨0, of_decide_eq_true positive⟩ : Fin n)
  have edges : Nat.card (StrictEdge (CategoryOrder order)) = (strictEdgeRoster n r).card := by
    rw [Nat.card_congr (strictEdgeEquiv order)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  intro cover
  have bound := strictEdge_card_le_of_firstMixedCocycleColouring point height cover
  rw [edges] at bound
  change (strictEdgeRoster n r).card ≤ 2 * (Fintype.card (Fin n) - 1) at bound
  rw [Fintype.card_fin] at bound
  exact (Nat.not_lt_of_ge bound) (of_decide_eq_true count)


#print axioms strictEdge_card_le_of_firstMixedCocycleColouring
#print axioms no_firstMixedCocycleColouring_of_denseHeightOneCheck

private theorem dense_mixed_of_order_retract {P Q : Type*}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    (embed : Q →o P) (retract : P →o Q) (fixed : ∀ a, retract (embed a) = a)
    (original : HasFirstMixedCocycleColouring P) : HasFirstMixedCocycleColouring Q := by
  classical
  have strict : StrictMono embed := by
    intro a b ab
    refine lt_of_le_of_ne (embed.monotone ab.le) ?_
    intro same
    apply ab.ne
    simpa only [fixed] using congrArg retract same
  have includes (s : BarycentricSubdivision Q) {a : Q} (member : a ∈ s.val) :
      embed a ∈ (barycentricMap embed s).val := by
    rw [barycentricMap_val]
    exact Finset.mem_image.mpr ⟨a,member,rfl⟩
  obtain ⟨colour,edges,triangles⟩ := original
  refine ⟨fun s => colour (barycentricMap embed s),?_,?_⟩
  · intro c
    obtain ⟨potential,exactOn⟩ := edges (c.pullback retract)
    refine ⟨fun side a => potential side (embed a),fun s a b aIn bIn ab => ?_⟩
    have found := exactOn (barycentricMap embed s) (includes s aIn) (includes s bIn) (strict ab)
    simpa only [BinaryOneCocycle.pullback,fixed] using found
  · intro c
    obtain ⟨potential,exactOn⟩ := triangles (c.pullback retract)
    refine ⟨fun side a b => potential side (embed a) (embed b),fun s t aIn bIn cIn => ?_⟩
    let T : OrderTriangle P :=
      ⟨embed t.first,embed t.middle,embed t.last,strict t.first_lt_middle,strict t.middle_lt_last⟩
    have found := exactOn (barycentricMap embed s) T (includes s aIn) (includes s bIn) (includes s cIn)
    simpa only [T,BinaryTwoCocycle.pullback,fixed,OrderTriangle.boundaryEval] using found

namespace DenseOrderMixedRetraction

structure Route where
  source : Rows
  model : Rows
  embed : List Nat
  retract : List Nat

def lookup (labels : List Nat) (i : Nat) : Nat := labels[i]?.getD 0

def rowLE (rows : Rows) (i j : Nat) : Bool := (i == j) || strict rows i j

private theorem rowLE_iff {n : Nat} {r : Rows} (order : StrictOrder n r) (i j : CategoryOrder order) :
    rowLE r i.val j.val = true ↔ i ≤ j := by
  change rowLE r i.val j.val = true ↔ i = j ∨ strict r i.val j.val = true
  simp only [rowLE,Bool.or_eq_true_iff,beq_iff_eq]
  exact or_congr ⟨fun equal => Fin.ext equal,fun equal => congrArg Fin.val equal⟩ Iff.rfl

def mapCheck (r s : Rows) (labels : List Nat) : Bool :=
  (List.range r.length).all (fun i => lookup labels i < s.length) &&
    (List.range r.length).all fun i =>
      (List.range r.length).all fun j => !rowLE r i j || rowLE s (lookup labels i) (lookup labels j)

private def orderMap {r s : Rows} (source : StrictOrder r.length r) (target : StrictOrder s.length s)
    {labels : List Nat} (checked : mapCheck r s labels = true) : CategoryOrder source →o CategoryOrder target :=
  let bound := (Bool.and_eq_true_iff.mp checked).1
  let maps (i : CategoryOrder source) : CategoryOrder target :=
    ⟨lookup labels i.val, of_decide_eq_true (List.all_eq_true.mp bound i.val (List.mem_range.mpr i.isLt))⟩
  ⟨maps,by
    intro i j le
    have row := List.all_eq_true.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 i.val (List.mem_range.mpr i.isLt))
      j.val (List.mem_range.mpr j.isLt)
    rw [(rowLE_iff source i j).mpr le,Bool.not_true,Bool.false_or] at row
    exact (rowLE_iff target (maps i) (maps j)).mp row⟩

def Route.check (route : Route) : Bool :=
  orderCheck route.model.length route.model && denseHeightOneCheck route.model.length route.model &&
    mapCheck route.model route.source route.embed && mapCheck route.source route.model route.retract &&
    (List.range route.model.length).all
      (fun i => lookup route.retract (lookup route.embed i) == i)

/-- A checked dense height-one order retract denies mixed colouring directly. -/
theorem Route.denies (route : Route) (checked : route.check = true)
    (source : StrictOrder route.source.length route.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder source) := by
  intro original
  simp only [Route.check,Bool.and_eq_true_iff] at checked
  obtain ⟨⟨⟨⟨strict,dense⟩,forward⟩,back⟩,fixed⟩ := checked
  let target := orderCheck_sound strict
  let embed := orderMap target source forward
  let retract := orderMap source target back
  have retracts (i : CategoryOrder target) : retract (embed i) = i := by
    apply Fin.ext
    exact beq_iff_eq.mp (List.all_eq_true.mp fixed i.val (List.mem_range.mpr i.isLt))
  exact no_firstMixedCocycleColouring_of_denseHeightOneCheck target dense
    (dense_mixed_of_order_retract embed retract retracts original)

#print axioms Route.denies
end DenseOrderMixedRetraction

end FiniteTopology.R865ElevenDenseMixedRetraction
