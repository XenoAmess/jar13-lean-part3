module

public import FiniteTopologyDeepEightStrictDrop
public import ThirteenBeatChainCertificates
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.DeepEightStrictDrop

open Topology MarkedOrder

/-- Every twelve-point ordinary-eight source with a strict ordinary drop
has punctured ordinary category at least five. -/
theorem twelve_point_target_lower (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {sourceDepth b targetDepth : Nat} (lower : b < 8)
    (profile : HasAtlasProfile M 8 sourceDepth b targetDepth) : 5 ≤ b := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  by_contra! small
  obtain ⟨_,_,connected,ends⟩ := profile
  obtain ⟨weak,before,after⟩ := ends.holds
  let sizes := sharpTwoBlockSizes 8 b
  obtain ⟨iso,pinned⟩ := strict_weakDeletion_add_four_marked_orderIso_canonical
    weak M.mark ((orderComponentCount_eq_one_iff_connected M.mark).mp connected)
    (by decide) lower before.1 after.1 (by omega)
  have upper (i : Fin 2) : sizes i ≤ 8 - b := by
    fin_cases i
    · change b - 1 ≤ 8 - b
      omega
    · exact le_rfl
  have target := WeakTwoIncidenceBlock.target_ordinary sizes (1 : Fin 2) (m := 8 - b) rfl upper
  let e : WeakTwoIncidenceBlock.Target sizes ≃o {z : M.Point // z ≠ M.mark} := by
    change {z : WeakTwoIncidenceBlock.Source sizes // z ≠ WeakTwoIncidenceBlock.mark sizes} ≃o _
    rw [← pinned]
    exact ThirteenNoBeatLayout.OneBeatCore.complementOrderIso iso (WeakTwoIncidenceBlock.mark sizes)
  have equal := after.1.unique (target.of_homeomorph (lowerSetHomeomorph e.symm))
  omega

theorem no_twelve_at_any_strict_drop (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {b targetDepth : Nat} (lower : b < 8) :
    ¬ HasAtlasProfile M 8 2 b targetDepth := by
  intro h
  have floor := twelve_point_target_lower M size lower h
  let slot : Fin 3 := ⟨b - 5, by omega⟩
  have equal : slot.val + 5 = b := by exact Nat.sub_add_cancel floor
  exact no_twelve slot M size (equal.symm ▸ h)

theorem marked_irreducible_at_any_strict_drop (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 13) {b targetDepth : Nat} (lower : b < 8)
    (actual : HasAtlasProfile M 8 2 b targetDepth) :
    NoSameColorBeat (fun z : M.Point => z = M.mark) :=
  atlas_irreducible_of_missing_predecessor (fun K _ card => no_twelve_at_any_strict_drop K card lower)
    M size actual

#print axioms twelve_point_target_lower
#print axioms no_twelve_at_any_strict_drop
#print axioms marked_irreducible_at_any_strict_drop

end FiniteTopology.DeepEightStrictDrop
