module

public import FiniteTopologyR865OrdinaryFour245Encoding

@[expose] public section

namespace FiniteTopology.HighTarget

theorem pilotCapsFrom_all_of_children {types : List Nat} {steps least : Nat} {test : Rows → Bool}
    (checked : ∀ head ∈ types, least ≤ head →
      (pilotCapsFrom types steps head).all (fun tail => test (head :: tail)) = true) :
    (pilotCapsFrom types (steps + 1) least).all test = true := by
  rw [pilotCapsFrom, List.all_flatMap]
  apply List.all_eq_true.mpr
  intro head member
  by_cases admits : least ≤ head
  · rw [if_pos admits, List.all_map]
    exact checked head member admits
  · simp [admits]

#print axioms pilotCapsFrom_all_of_children

end FiniteTopology.HighTarget
