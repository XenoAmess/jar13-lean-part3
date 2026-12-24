module

public import FiniteTopologyR490ArchivedNoBeatFast
public import ThirteenOneBeatCoreScreen

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts WeakDeletionMaskedBeat ObstructionStructure

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem noSuccessor_iff {n : Nat} {r : Rows} (ord : StrictOrder n r) (x : CategoryOrder ord) :
    noSuccessor r (show Fin n from x) = true ↔ IsMax x := by
  simp only [noSuccessor, List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true']
  constructor
  · intro no y le
    change x = y ∨ strict r x.val y.val = true at le
    rcases le with eq | rel
    · exact eq.symm.le
    · simp [no y] at rel
  · intro max y
    apply Bool.eq_false_iff.mpr
    intro yes
    have step : x < (show CategoryOrder ord from y) := yes
    exact not_le_of_gt (α := CategoryOrder ord) step (max (le_of_lt step))


theorem maxCount_eq {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    maxCount n r = (maxima (CategoryOrder ord)).card := by
  rw [← ThirteenNoBeatLayout.OneBeatCore.countMaxima_eq ord]
  unfold maxCount ThirteenNoBeatLayout.OneBeatCore.countMaxima
  congr 1
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  exact (noSuccessor_iff ord x).trans
    (beq_iff_eq.trans (ThirteenNoBeatLayout.extensionAbove_eq_zero_iff_isMax ord x)).symm

#print axioms maxCount_eq

end FiniteTopology.R490FloorChecks
