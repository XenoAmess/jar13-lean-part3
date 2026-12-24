module

public import FiniteTopologySharpRise426Roster02
public import FiniteTopologySharpRise426Verified02Lane00
public import FiniteTopologySharpRise426Verified02Lane01
public import FiniteTopologySharpRise426Verified02Lane02
public import FiniteTopologySharpRise426Verified02Lane03
public import FiniteTopologySharpRise426Verified02Lane04
public import FiniteTopologySharpRise426Verified02Lane05
public import FiniteTopologySharpRise426Verified02Lane06
public import FiniteTopologySharpRise426Verified02Lane07
public import FiniteTopologySharpRise426Verified02Lane08
public import FiniteTopologySharpRise426Verified02Lane09
public import FiniteTopologySharpRise426Verified02Lane10
public import FiniteTopologySharpRise426Verified02Lane11
public import FiniteTopologySharpRise426Verified02Lane12
public import FiniteTopologySharpRise426Verified02Lane13
public import FiniteTopologySharpRise426Verified02Lane14

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem roster02_covers {r : Rows} (inside : r ∈ Shape426Light.roster02) : HasCheckedRow r := by
  have inList := Array.mem_toList_iff.mpr inside
  simp only [Shape426Light.roster02, List.toList_toArray] at inList
  obtain ⟨piece, present, within⟩ := List.mem_flatten.mp inList
  simp only [Shape426Light.archive02, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at present
  rcases present with inLane00 | inLane01 | inLane02 | inLane03 | inLane04 | inLane05 | inLane06 | inLane07 | inLane08 | inLane09 | inLane10 | inLane11 | inLane12 | inLane13 | inLane14
  · exact lane02_00_covers (List.mem_flatten.mpr ⟨piece, inLane00, within⟩)
  · exact lane02_01_covers (List.mem_flatten.mpr ⟨piece, inLane01, within⟩)
  · exact lane02_02_covers (List.mem_flatten.mpr ⟨piece, inLane02, within⟩)
  · exact lane02_03_covers (List.mem_flatten.mpr ⟨piece, inLane03, within⟩)
  · exact lane02_04_covers (List.mem_flatten.mpr ⟨piece, inLane04, within⟩)
  · exact lane02_05_covers (List.mem_flatten.mpr ⟨piece, inLane05, within⟩)
  · exact lane02_06_covers (List.mem_flatten.mpr ⟨piece, inLane06, within⟩)
  · exact lane02_07_covers (List.mem_flatten.mpr ⟨piece, inLane07, within⟩)
  · exact lane02_08_covers (List.mem_flatten.mpr ⟨piece, inLane08, within⟩)
  · exact lane02_09_covers (List.mem_flatten.mpr ⟨piece, inLane09, within⟩)
  · exact lane02_10_covers (List.mem_flatten.mpr ⟨piece, inLane10, within⟩)
  · exact lane02_11_covers (List.mem_flatten.mpr ⟨piece, inLane11, within⟩)
  · exact lane02_12_covers (List.mem_flatten.mpr ⟨piece, inLane12, within⟩)
  · exact lane02_13_covers (List.mem_flatten.mpr ⟨piece, inLane13, within⟩)
  · exact lane02_14_covers (List.mem_flatten.mpr ⟨piece, inLane14, within⟩)

#print axioms roster02_covers

end FiniteTopology.HighTarget.Shape426
