module

public import Mathlib.Logic.Equiv.Fin.Basic
public import FiniteTopologyR490FloorUpperBranches

@[expose] public section

namespace FiniteTopology.R139NoBeatM3T2

open Topology R490FloorChecks

/-- Delete `p` and compress the surviving labels. The parameter `n` is the
number of surviving vertices. -/
def vertexDeletionRows {n : Nat} (r : Rows) (p : Fin (n + 1)) : Rows :=
  (List.finRange n).map fun i =>
    let x := row r (p.succAbove i)
    (x % 2 ^ p.val) ||| ((x >>> (p.val + 1)) <<< p.val)

theorem vertexDeletionRows_strict {n : Nat} (r : Rows) (p : Fin (n + 1)) (i j : Fin n) :
    strict (vertexDeletionRows r p) i j = strict r (p.succAbove i) (p.succAbove j) := by
  have hi : i.val < (List.finRange n).length := by simp
  have hget : (List.finRange n)[i.val]? = some i := by
    rw [List.getElem?_eq_getElem hi]
    exact congrArg some (by rw [List.getElem_finRange hi]; rfl)
  change (row (vertexDeletionRows r p) i).testBit j =
    (row r (p.succAbove i)).testBit (p.succAbove j)
  rw [row, vertexDeletionRows, List.getElem?_map, hget]
  simp only [Option.map_some, Option.getD_some, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hj : j.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    simp [hj, Nat.not_le_of_gt hj]
  · have hge := Nat.le_of_not_gt hj
    rw [Fin.succAbove_of_le_castSucc _ _ hge]
    simp [hj, hge, show p.val + 1 + (j.val - p.val) = j.val + 1 by omega]

theorem vertexDeletionRows_strictOrder {n : Nat} {r : Rows} (hr : StrictOrder (n + 1) r)
    (p : Fin (n + 1)) : StrictOrder n (vertexDeletionRows r p) := by
  constructor
  · intro i
    rw [vertexDeletionRows_strict]
    exact hr.irrefl (p.succAbove i)
  · intro i j k hij hjk
    rw [vertexDeletionRows_strict] at hij hjk ⊢
    exact hr.trans (p.succAbove i) (p.succAbove j) (p.succAbove k) hij hjk

/-- Relabel an encoded vertex deletion by the inclusion at the matching pin. -/
noncomputable def deletionIso {n : Nat} {r : Rows} (source : StrictOrder (n + 1) r)
    (mark : Fin (n + 1)) :
    CategoryOrder (vertexDeletionRows_strictOrder source mark) ≃o
      {x : CategoryOrder source // x ≠ mark} := by
  refine ⟨finSuccAboveEquiv mark, fun {u v} => ?_⟩
  let a : Fin n := u
  let b : Fin n := v
  change (mark.succAbove a = mark.succAbove b ∨
      strict r (mark.succAbove a) (mark.succAbove b) = true) ↔
    (a = b ∨ strict (vertexDeletionRows r mark) a b = true)
  rw [vertexDeletionRows_strict]
  exact Fin.succAbove_right_injective.eq_iff.or Iff.rfl


/-- The original M3T2 direct route uses the existing four-branch checker on
the immediate twelve-point deletion. -/
theorem direct_branch_floor {r : Rows} {b : Nat} (source : StrictOrder 13 r)
    (mark : Fin 13) (checked : branchFloorCheck 12 4 (vertexDeletionRows r mark) = true)
    (cover : HasCategoricalOpenCover
      (WithLowerSet {x : CategoryOrder source // x ≠ mark}) b) : 4 ≤ b :=
  branchFloorCheck_sound (vertexDeletionRows_strictOrder source mark) checked
    (cover.of_homeomorph (lowerSetHomeomorph (deletionIso source mark)))

#print axioms direct_branch_floor

end FiniteTopology.R139NoBeatM3T2
