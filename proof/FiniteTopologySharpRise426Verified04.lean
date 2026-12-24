module

public import FiniteTopologySharpRise426Roster04
public import FiniteTopologySharpRise426Verified04Lane00
public import FiniteTopologySharpRise426Verified04Lane01
public import FiniteTopologySharpRise426Verified04Lane02
public import FiniteTopologySharpRise426Verified04Lane03
public import FiniteTopologySharpRise426Verified04Lane04
public import FiniteTopologySharpRise426Verified04Lane05
public import FiniteTopologySharpRise426Verified04Lane06
public import FiniteTopologySharpRise426Verified04Lane07
public import FiniteTopologySharpRise426Verified04Lane08

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem roster04_covers {r : Rows} (inside : r ∈ Shape426Light.roster04) : HasCheckedRow r := by
  have inList := Array.mem_toList_iff.mpr inside
  simp only [Shape426Light.roster04, List.toList_toArray] at inList
  obtain ⟨piece, present, within⟩ := List.mem_flatten.mp inList
  simp only [Shape426Light.archive04, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at present
  rcases present with inLane00 | inLane01 | inLane02 | inLane03 | inLane04 | inLane05 | inLane06 | inLane07 | inLane08
  · exact lane04_00_covers (List.mem_flatten.mpr ⟨piece, inLane00, within⟩)
  · exact lane04_01_covers (List.mem_flatten.mpr ⟨piece, inLane01, within⟩)
  · exact lane04_02_covers (List.mem_flatten.mpr ⟨piece, inLane02, within⟩)
  · exact lane04_03_covers (List.mem_flatten.mpr ⟨piece, inLane03, within⟩)
  · exact lane04_04_covers (List.mem_flatten.mpr ⟨piece, inLane04, within⟩)
  · exact lane04_05_covers (List.mem_flatten.mpr ⟨piece, inLane05, within⟩)
  · exact lane04_06_covers (List.mem_flatten.mpr ⟨piece, inLane06, within⟩)
  · exact lane04_07_covers (List.mem_flatten.mpr ⟨piece, inLane07, within⟩)
  · exact lane04_08_covers (List.mem_flatten.mpr ⟨piece, inLane08, within⟩)

#print axioms roster04_covers

end FiniteTopology.HighTarget.Shape426
