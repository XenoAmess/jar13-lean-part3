module

public import FiniteTopologySharpRise426Roster10
public import FiniteTopologySharpRise426Verified10Lane00

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem roster10_covers {r : Rows} (inside : r ∈ Shape426Light.roster10) : HasCheckedRow r := by
  have inList := Array.mem_toList_iff.mpr inside
  simp only [Shape426Light.roster10, List.toList_toArray] at inList
  obtain ⟨piece, present, within⟩ := List.mem_flatten.mp inList
  simp only [Shape426Light.archive10, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at present
  exact lane10_00_covers (List.mem_flatten.mpr ⟨piece, present, within⟩)

#print axioms roster10_covers

end FiniteTopology.HighTarget.Shape426
