module

public import FiniteTopologyThreeMaximalBases733

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

set_option maxHeartbeats 0
set_option maxRecDepth 90000

open MaximalCensusReferee

local notation "baseRows" => (fun m : Nat => projected08.filter (fun s => decide (m ≤ numericMinCount 8 s)))

theorem sizes :
    (baseRows 3).length = 705 ∧
    (baseRows 4).length = 492 ∧
    (baseRows 5).length = 173 := by
  decide +kernel

theorem monotone_lists {m d : Nat} (le : m ≤ d) :
    baseRows d ⊆ baseRows m := by
  intro s member
  obtain ⟨hit, enough⟩ := List.mem_filter.mp member
  exact List.mem_filter.mpr ⟨hit, decide_eq_true (le.trans (of_decide_eq_true enough))⟩

#print axioms sizes
#print axioms monotone_lists
end FiniteTopology.ExposedUpBeats
