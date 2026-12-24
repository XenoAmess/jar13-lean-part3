module

public import FiniteTopologyR139OneBeatCompatibleFloor
public import FiniteTopologyBeatReduction
public import FiniteTopologyTopologicalEncoding
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace FiniteTopology.R139OneBeat

open Topology ContinuousMap ObstructionStructure MarkedOrder

set_option linter.style.haveILetI false

/-- A beat-free finite order is isomorphic to any strongly homotopy equivalent
order with the same number of points. Only the beat-free side is needed. -/
private theorem orderIso_of_equal_size {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]
    (free : NoBeat P) (size : Fintype.card P = Fintype.card Q)
    (equiv : WithUpperSet P ≃ₕ WithUpperSet Q) : Nonempty (P ≃o Q) := by
  letI : TopologicalSpace P := Topology.upperSet P
  letI : TopologicalSpace Q := Topology.upperSet Q
  letI : Topology.IsUpperSet P := ⟨rfl⟩
  letI : Topology.IsUpperSet Q := ⟨rfl⟩
  let f : C(P, Q) := equiv.toFun
  let g : C(Q, P) := equiv.invFun
  have identity := eq_id_of_homotopic_id free (g.comp f) equiv.left_inv.symm
  have left : Function.LeftInverse g f := fun x => congrArg (fun h : C(P, P) => h x) identity
  have bijective : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨left.injective, size⟩
  have forward : Monotone f := Topology.IsUpperSet.monotone_iff_continuous.mpr f.continuous
  have backward : Monotone g := Topology.IsUpperSet.monotone_iff_continuous.mpr g.continuous
  refine ⟨⟨Equiv.ofBijective f bijective, ?_⟩⟩
  intro x y
  change f x ≤ f y ↔ x ≤ y
  constructor
  · intro h
    rw [← left x, ← left y]
    exact backward h
  · exact fun h => forward h

/-- Deleting any ordinary beat point gives a beat-free predecessor if one
ordinary beat deletion already reaches a beat-free order. -/
theorem alternate_fold_noBeat {P : Type*} [PartialOrder P] [Fintype P] {v y : P}
    (given : UpBeat v ∨ DownBeat v) (other : UpBeat y ∨ DownBeat y)
    (core : NoBeat {p : P // p ≠ v}) : NoBeat {p : P // p ≠ y} := by
  classical
  obtain ⟨toCore⟩ := beatDeletion_homotopyEquiv given
  obtain ⟨toOther⟩ := beatDeletion_homotopyEquiv other
  have size : Fintype.card {p : P // p ≠ v} = Fintype.card {p : P // p ≠ y} := by
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  obtain ⟨iso⟩ := orderIso_of_equal_size core size (toCore.symm.trans toOther)
  exact (noBeat_orderIso_iff iso).mp core

/-- Any available compatible fold suffices in the one-beat stratum, even if
the given fold to the ordinary core does not preserve the mark. -/
theorem target_floor_of_nonrigid_one_step (M : MarkedOrder.{0}) {b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M 7 2 b j)
    {v : M.Point} (given : UpBeat v ∨ DownBeat v)
    (core : NoBeat {p : M.Point // p ≠ v})
    (nonrigid : ¬ NoSameColorBeat (fun p : M.Point => p = M.mark)) :
    6 ≤ b := by
  classical
  letI : Finite M.Point := actual.2.choose
  letI : Fintype M.Point := Fintype.ofFinite _
  by_contra! lower
  apply nonrigid
  apply (noSameColorBeat_mark_iff M.mark).mpr
  intro y d away other dominated
  have free := alternate_fold_noBeat given dominated.isBeat core
  have floor := target_floor_of_compatible_fold M size actual away other dominated free
  omega

#print axioms alternate_fold_noBeat
#print axioms target_floor_of_nonrigid_one_step

end FiniteTopology.R139OneBeat
