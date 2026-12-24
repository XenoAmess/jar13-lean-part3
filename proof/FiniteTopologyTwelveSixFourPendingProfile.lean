module

public import FiniteTopologyTwelveSixFourNoBeatArchiveGate

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open Topology ObstructionStructure WeakDeletionMaskedBeat

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- A verified marked-source address, after transport to the actual marked
space, rules out an endpoint of ordinary category four at any depth. -/
theorem no_actual_profile_of_pending_address
    {M : MarkedOrder.{0}} [Fintype M.Point] [DecidableEq M.Point]
    {a i j : Nat} (actual : HasAtlasProfile M a i 4 j)
    {row : Rows} (order : StrictOrder 12 row) (labels : CategoryOrder order ≃o M.Point)
    {pending targets : List Rows} (source : row ∈ pending)
    (checked : pending.all (pendingCheck targets) = true) (targetFloor : Floor.Denied targets) :
    False := by
  classical
  obtain ⟨_, _, _, ends⟩ := actual
  obtain ⟨weakPoint, _, after⟩ := ends.holds
  let mark := labels.symm M.mark
  have pin : labels mark = M.mark := labels.apply_symm_apply M.mark
  have weak := (isWeakPoint_orderIso_iff labels mark).mpr (pin.symm ▸ weakPoint)
  have passed := maskedWeak_of_weak order mark weak
  have atRow := List.all_eq_true.mp checked row source
  have atMark : !maskedWeak (upperMasks 12 row) (lowerMasks 12 row) mark ||
      targets.contains (Floor.survivor row (show Fin 12 from mark)) := by
    simpa only [pendingCheck] using List.all_eq_true.mp atRow mark (List.mem_finRange mark)
  have found : Floor.survivor row (show Fin 12 from mark) ∈ targets := by
    apply List.contains_iff_mem.mp
    simpa only [passed, Bool.not_true, Bool.false_or] using atMark
  let targetIso : {y : CategoryOrder order // y ≠ mark} ≃o {y : M.Point // y ≠ M.mark} :=
    ⟨labels.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = mark) ↔ (labels y = M.mark)
      rw [← pin, labels.injective.eq_iff])), labels.map_rel_iff'⟩
  exact Floor.excluded_after_deletion targetFloor order mark found (after.of_orderIso targetIso)

#print axioms no_actual_profile_of_pending_address

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
