module

public import FiniteTopologySharpRise426Roster08
public import FiniteTopologySharpRise426Verified08Lane00
public import FiniteTopologySharpRise426Verified08Lane01

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem roster08_covers {r : Rows} (inside : r ∈ Shape426Light.roster08) : HasCheckedRow r := by
  have inList := Array.mem_toList_iff.mpr inside
  simp only [Shape426Light.roster08, List.toList_toArray] at inList
  obtain ⟨piece, present, within⟩ := List.mem_flatten.mp inList
  simp only [Shape426Light.archive08, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at present
  rcases present with inLane00 | inLane01
  · exact lane08_00_covers (List.mem_flatten.mpr ⟨piece, inLane00, within⟩)
  · exact lane08_01_covers (List.mem_flatten.mpr ⟨piece, inLane01, within⟩)

#print axioms roster08_covers

end FiniteTopology.HighTarget.Shape426
