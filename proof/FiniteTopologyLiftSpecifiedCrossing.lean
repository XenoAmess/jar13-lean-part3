module

public import FiniteTopologyRigidRepresentativeAtSurvivor

@[expose] public section

namespace FiniteTopology.SpecifiedSurvivor

open Topology ContinuousMap ObstructionStructure
universe u

theorem survivor_geometry {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x : P} {v w a b i j : Nat} (connected : orderComponentCount P = 1)
    (weak : IsWeakPoint x) (shallow : i ≤ 1) (deep : 1 < j)
    (before : OrderCategoryDepthAt P v 2 a i)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} w 2 b j)
    {s : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ s)
    (free : NoBeat s) : orderComponentCount s = 1 ∧ ¬ HeightLEOne s := by
  obtain ⟨stable, depth⟩ := before.2.2
  have cover := ((leastStableSubdivisionDepth_le_iff stable 1).mp (depth.le.trans shallow)).1
  obtain ⟨_, t, clean, chosen, tall, _, _, root, walks⟩ :=
    connectedWeakDeletion_firstTwoCoverRise_survivorCore connected weak cover deep after
  obtain ⟨e⟩ := transport_core path chosen free clean (HomotopyEquiv.refl _)
  have conn := (orderComponentCount_eq_one_iff_connected root).mpr walks
  refine ⟨(orderComponentCount_congr e).trans conn, ?_⟩
  intro short
  apply tall
  intro x y z xy yz
  exact short (e.symm.strictMono xy) (e.symm.strictMono yz)

/-- An implication on rigid marks and tall connected survivors applies
to any connected source and any beat-free survivor of the same size. -/
theorem lift_crossing {v w a b i j n m : Nat} {D : Prop}
    (caseProof : ∀ {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P},
      Nat.card P ≤ m → IsWeakPoint x →
      (∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x) →
      OrderCategoryDepthAt P v 2 a i → OrderCategoryDepthAt {z : P // z ≠ x} w 2 b j →
      ∀ {t : Finset {z : P // z ≠ x}}, BeatDeletionPath Finset.univ t →
        Fintype.card t = n → orderComponentCount t = 1 → NoBeat t → ¬ HeightLEOne t → D)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ m) (connected : orderComponentCount P = 1)
    (weak : IsWeakPoint x) (shallow : i ≤ 1) (deep : 1 < j)
    (before : OrderCategoryDepthAt P v 2 a i)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} w 2 b j)
    {s : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ s)
    (size : Fintype.card s = n) (free : NoBeat s) : D := by
  obtain ⟨conn, tall⟩ := survivor_geometry connected weak shallow deep before after path free
  obtain ⟨N, nf, nd, bound, marked, rigid, first, last, t, witness, clean, ⟨e⟩⟩ :=
    rigid_representative weak before after path free
  apply caseProof (P := N.Point) (bound.trans small) marked rigid first last witness
    ((Fintype.card_congr e.symm.toEquiv).trans size) ((orderComponentCount_congr e.symm).trans conn) clean
  intro short
  apply tall
  intro x y z xy yz
  exact short (e.strictMono xy) (e.strictMono yz)

#print axioms survivor_geometry
#print axioms lift_crossing
end FiniteTopology.SpecifiedSurvivor
