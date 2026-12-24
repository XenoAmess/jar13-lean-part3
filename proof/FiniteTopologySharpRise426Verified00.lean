module

public import FiniteTopologySharpRise426Roster00
public import FiniteTopologySharpRise426Verified00Lane00
public import FiniteTopologySharpRise426Verified00Lane01
public import FiniteTopologySharpRise426Verified00Lane02

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem roster00_covers {r : Rows} (inside : r ∈ Shape426Light.roster00) : HasCheckedRow r := by
  have inList := Array.mem_toList_iff.mpr inside
  simp only [Shape426Light.roster00, List.toList_toArray] at inList
  obtain ⟨piece, present, within⟩ := List.mem_flatten.mp inList
  simp only [Shape426Light.archive00, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at present
  rcases present with inLane00 | inLane01 | inLane02
  · exact lane00_00_covers (List.mem_flatten.mpr ⟨piece, inLane00, within⟩)
  · exact lane00_01_covers (List.mem_flatten.mpr ⟨piece, inLane01, within⟩)
  · exact lane00_02_covers (List.mem_flatten.mpr ⟨piece, inLane02, within⟩)

#print axioms roster00_covers

end FiniteTopology.HighTarget.Shape426
