module

public import FiniteTopologyLSWeakDeletionHighTargetTwoMiddle
public import FiniteTopologyWeakPointSpace
import all FiniteTopologyModernSharpDropProof
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure
open private beatDeletion_ordinary_connected not_isolated_of_connected from FiniteTopologyModernSharpDropProof

/-- In the original two-minima and two-middle shape, the eight maxima require
eight different categorical opens of the actual one-beat extension. -/
theorem ordinary_ge_eight_of_original722
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {v : P}
    (beat : UpBeat v ∨ DownBeat v) (core : NoBeat {y : P // y ≠ v})
    (many : 1 < Nat.card {y : P // y ≠ v})
    (shape : letI : Fintype {y : P // y ≠ v} := Fintype.ofFinite _
      (minima {y : P // y ≠ v}).card = 2 ∧
      (middle {y : P // y ≠ v}).card = 2 ∧ (maxima {y : P // y ≠ v}).card = 8)
    (connected : ∀ y, (comparabilitySetoid P).r y v)
    {a : Nat} (before : HasOrdinaryCategory (WithLowerSet P) a) : 8 ≤ a := by
  classical
  let Q := {y : P // y ≠ v}
  letI : Fintype Q := Fintype.ofFinite _
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp many
  obtain ⟨_, base, reaches⟩ := beatDeletion_ordinary_connected v connected beat before
  have noIsolated := not_isolated_of_connected base reaches
  obtain ⟨mins, mids, maxs⟩ := shape
  change (minima Q).card = 2 at mins
  change (middle Q).card = 2 at mids
  change (maxima Q).card = 8 at maxs
  obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (show 1 < (middle Q).card by omega)
  obtain ⟨opens, categorical, covers⟩ := before.1
  choose chart includes using fun y : maxima Q => covers (WithLowerSet.toLowerSet y.val.val)
  have inj : Function.Injective chart := by
    intro y z same
    by_contra apart
    have rejected := two_maxima_separated_of_weakDeletion_two_minima_two_middle
      (isWeakPoint_of_beat beat) core noIsolated mins.le mids.le (mem_middle.mp im)
      (mem_middle.mp jm) ij (mem_maxima.mp y.property) (mem_maxima.mp z.property)
      (fun eq => apart (Subtype.ext eq)) (includes y) (same.symm ▸ includes z)
    exact rejected (categorical _)
  have count := Fintype.card_le_of_injective chart inj
  simpa only [Fintype.card_coe, Fintype.card_fin, maxs] using count

#print axioms ordinary_ge_eight_of_original722

end FiniteTopology.WeakTwoThirteenSevenTwoModern
