module

public import FiniteTopologyR490NoBeatLightBridge
public import FiniteTopologyR490FloorCoreSoundness
import all FiniteTopologyR490NoBeatLightBridge
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open Topology WeakDeletionMaskedBeat WeakTwoBlockDrop
open private lightUpperMasks_eq lightLowerMasks_eq lightMaskedGreedy_eq lightPairMask_eq
  from FiniteTopologyR490NoBeatLightBridge

/-- The same two-ideal test as in the original maximal-pair cutoff, with the witnesses fixed. -/
def pairGreedy (n : Nat) (r : Rows) (a b : Fin n) : Bool :=
  greedyBeatContraction r n ((List.range n).filter (pairFilter r a b))

theorem pairGreedy_eq_light (n : Nat) (r : Rows) (a b : Fin n) :
    pairGreedy n r a b =
      Light.maskedGreedy (Light.upperMasks n r) (Light.lowerMasks n r) n
        (Light.pairMask (Light.lowerMasks n r) a b) := by
  rw [lightUpperMasks_eq, lightLowerMasks_eq, lightMaskedGreedy_eq, lightPairMask_eq,
    maskedGreedy_eq, pairMask_activePoints, pairGreedy]

theorem pairGreedy_iff_contractible {n : Nat} {r : Rows} (ord : StrictOrder n r) (a b : Fin n) :
    let pred : Fin n → Prop := fun x =>
      @LE.le (Fin n) ord.toPartialOrder.toLE x a ∨ @LE.le (Fin n) ord.toPartialOrder.toLE x b
    let order := @Subtype.partialOrder (Fin n) ord.toPartialOrder pred
    pairGreedy n r a b = true ↔
      @ContractibleSpace (WithUpperSet (Subtype pred)) (@Topology.upperSet (Subtype pred) order.toPreorder) := by
  let test := pairFilter r a b
  have compare (x : Fin n) : test x.val = true ↔
      @LE.le (Fin n) ord.toPartialOrder.toLE x a ∨ @LE.le (Fin n) ord.toPartialOrder.toLE x b := by
    change test x.val = true ↔ (x = a ∨ strict r x.val a.val = true) ∨
      (x = b ∨ strict r x.val b.val = true)
    simp [test, pairFilter, Bool.or_eq_true, Fin.ext_iff]
  have bounded : ∀ v ∈ (List.range n).filter test, v < n :=
    fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have room : ((List.range n).filter test).length ≤ n + 1 :=
    (List.length_filter_le test (List.range n)).trans (by simp)
  exact (greedyBeatContraction_iff ord (fuel := n)
    (List.nodup_range.filter test) bounded room).trans
      (activeContractible_full_filter_iff ord test
        (fun x => @LE.le (Fin n) ord.toPartialOrder.toLE x a ∨
          @LE.le (Fin n) ord.toPartialOrder.toLE x b) compare)

theorem pairGreedy_of_induced_ideal {n N : Nat} {r s : Rows}
    (small : StrictOrder n r) (large : StrictOrder N s)
    (f : Fin n → Fin N) (injective : Function.Injective f)
    (preserves : ∀ x y : Fin n, strict s (f x).val (f y).val = strict r x.val y.val)
    (a b : Fin n)
    (hits : ∀ x : Fin N,
      @LE.le (Fin N) large.toPartialOrder.toLE x (f a) ∨
      @LE.le (Fin N) large.toPartialOrder.toLE x (f b) → ∃ z, f z = x) :
    pairGreedy n r a b = pairGreedy N s (f a) (f b) := by
  letI := small.toPartialOrder
  letI := large.toPartialOrder
  have preservesLe (x y : Fin n) :
      @LE.le (Fin N) large.toPartialOrder.toLE (f x) (f y) ↔
      @LE.le (Fin n) small.toPartialOrder.toLE x y := by
    change (f x = f y ∨ strict s (f x).val (f y).val = true) ↔
      (x = y ∨ strict r x.val y.val = true)
    rw [injective.eq_iff, preserves]
  let A := {x : Fin n // @LE.le (Fin n) small.toPartialOrder.toLE x a ∨
    @LE.le (Fin n) small.toPartialOrder.toLE x b}
  let B := {x : Fin N // @LE.le (Fin N) large.toPartialOrder.toLE x (f a) ∨
    @LE.le (Fin N) large.toPartialOrder.toLE x (f b)}
  let poA : PartialOrder A := @Subtype.partialOrder (Fin n) small.toPartialOrder _
  let poB : PartialOrder B := @Subtype.partialOrder (Fin N) large.toPartialOrder _
  let lift : A → B := fun x =>
    ⟨f x.val, ((preservesLe x.val a).symm.or (preservesLe x.val b).symm).mp x.property⟩
  have onto : Function.Surjective lift := by
    intro y
    obtain ⟨x, same⟩ := hits y.val y.property
    have member := ((preservesLe x a).or (preservesLe x b)).mp (same.symm ▸ y.property)
    exact ⟨⟨x,member⟩, Subtype.ext same⟩
  have oneToOne : Function.Injective lift := by
    intro x y equal
    exact Subtype.ext (injective (congrArg Subtype.val equal))
  let order : @OrderIso A B poA.toLE poB.toLE :=
    ⟨Equiv.ofBijective lift ⟨oneToOne, onto⟩, fun {x y} => preservesLe x.val y.val⟩
  apply Bool.eq_iff_iff.mpr
  exact (pairGreedy_iff_contractible small a b).trans
    ((@upperSetHomeomorph A B poA.toPreorder poB.toPreorder order).contractibleSpace_iff.trans
      (pairGreedy_iff_contractible large (f a) (f b)).symm)

#print axioms pairGreedy_eq_light
#print axioms pairGreedy_iff_contractible
#print axioms pairGreedy_of_induced_ideal

end FiniteTopology.R490FloorChecks
