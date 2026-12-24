module

public import FiniteTopologyTwelveDeepSixFourSmallBankModels
public import FiniteTopologyLSCheckedPermutation

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage

open Topology

structure SmallBankRelabeling where
  raw : Rows
  model : Rows
  permutation : List Nat

def SmallBankRelabeling.check (n : Nat) (entry : SmallBankRelabeling) : Bool :=
  (((entry.raw.length == n) && (entry.model.length == n)) &&
    smallModelRows.contains entry.model) &&
    checkedPermutation n entry.raw entry.model entry.permutation

private theorem smallBankModelOrder {n : Nat} {raw model : Rows}
    (order : StrictOrder n raw) (relabeled : Isomorphic n raw model) :
    StrictOrder n model := by
  obtain ⟨labels, compare⟩ := relabeled
  constructor
  · intro i
    obtain ⟨i, rfl⟩ := labels.surjective i
    rw [← compare i i]
    exact order.irrefl i
  · intro i j k ij jk
    obtain ⟨i, rfl⟩ := labels.surjective i
    obtain ⟨j, rfl⟩ := labels.surjective j
    obtain ⟨k, rfl⟩ := labels.surjective k
    rw [← compare i j] at ij
    rw [← compare j k] at jk
    rw [← compare i k]
    exact order.trans i j k ij jk

theorem smallBankOfRelabeled {n : Nat} {entries : List SmallBankRelabeling}
    (verified : entries.all (SmallBankRelabeling.check n) = true) :
    FixedSmallCoverBank 5 (entries.map SmallBankRelabeling.raw) := by
  intro m row order length found
  obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp found
  have evidence := List.all_eq_true.mp verified entry listed
  simp only [SmallBankRelabeling.check, Bool.and_eq_true, beq_iff_eq] at evidence
  obtain ⟨⟨⟨rawLength, modelLength⟩, modelListed⟩, permuted⟩ := evidence
  have width : m = n := length.symm.trans rawLength
  cases width
  let relabeled := isomorphic_of_checkedPermutation permuted
  let modelOrder := smallBankModelOrder order relabeled
  obtain ⟨iso⟩ := orderIso_of_checkedPermutation order modelOrder permuted
  have onModel :=
    small_model_bank modelOrder modelLength (List.contains_iff_mem.mp modelListed)
  exact onModel.of_homeomorph (lowerSetHomeomorph iso)

#print axioms smallBankOfRelabeled

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage
