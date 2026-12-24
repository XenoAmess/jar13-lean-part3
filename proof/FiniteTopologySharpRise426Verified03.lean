module

public import FiniteTopologySharpRise426Roster03
public import FiniteTopologySharpRise426Verified03Lane00
public import FiniteTopologySharpRise426Verified03Lane01
public import FiniteTopologySharpRise426Verified03Lane02
public import FiniteTopologySharpRise426Verified03Lane03
public import FiniteTopologySharpRise426Verified03Lane04
public import FiniteTopologySharpRise426Verified03Lane05
public import FiniteTopologySharpRise426Verified03Lane06
public import FiniteTopologySharpRise426Verified03Lane07
public import FiniteTopologySharpRise426Verified03Lane08
public import FiniteTopologySharpRise426Verified03Lane09
public import FiniteTopologySharpRise426Verified03Lane10
public import FiniteTopologySharpRise426Verified03Lane11
public import FiniteTopologySharpRise426Verified03Lane12
public import FiniteTopologySharpRise426Verified03Lane13
public import FiniteTopologySharpRise426Verified03Lane14
public import FiniteTopologySharpRise426Verified03Lane15
public import FiniteTopologySharpRise426Verified03Lane16
public import FiniteTopologySharpRise426Verified03Lane17
public import FiniteTopologySharpRise426Verified03Lane18

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem roster03_covers {r : Rows} (inside : r ∈ Shape426Light.roster03) : HasCheckedRow r := by
  have inList := Array.mem_toList_iff.mpr inside
  simp only [Shape426Light.roster03, List.toList_toArray] at inList
  obtain ⟨piece, present, within⟩ := List.mem_flatten.mp inList
  simp only [Shape426Light.archive03, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at present
  rcases present with inLane00 | inLane01 | inLane02 | inLane03 | inLane04 | inLane05 | inLane06 | inLane07 | inLane08 | inLane09 | inLane10 | inLane11 | inLane12 | inLane13 | inLane14 | inLane15 | inLane16 | inLane17 | inLane18
  · exact lane03_00_covers (List.mem_flatten.mpr ⟨piece, inLane00, within⟩)
  · exact lane03_01_covers (List.mem_flatten.mpr ⟨piece, inLane01, within⟩)
  · exact lane03_02_covers (List.mem_flatten.mpr ⟨piece, inLane02, within⟩)
  · exact lane03_03_covers (List.mem_flatten.mpr ⟨piece, inLane03, within⟩)
  · exact lane03_04_covers (List.mem_flatten.mpr ⟨piece, inLane04, within⟩)
  · exact lane03_05_covers (List.mem_flatten.mpr ⟨piece, inLane05, within⟩)
  · exact lane03_06_covers (List.mem_flatten.mpr ⟨piece, inLane06, within⟩)
  · exact lane03_07_covers (List.mem_flatten.mpr ⟨piece, inLane07, within⟩)
  · exact lane03_08_covers (List.mem_flatten.mpr ⟨piece, inLane08, within⟩)
  · exact lane03_09_covers (List.mem_flatten.mpr ⟨piece, inLane09, within⟩)
  · exact lane03_10_covers (List.mem_flatten.mpr ⟨piece, inLane10, within⟩)
  · exact lane03_11_covers (List.mem_flatten.mpr ⟨piece, inLane11, within⟩)
  · exact lane03_12_covers (List.mem_flatten.mpr ⟨piece, inLane12, within⟩)
  · exact lane03_13_covers (List.mem_flatten.mpr ⟨piece, inLane13, within⟩)
  · exact lane03_14_covers (List.mem_flatten.mpr ⟨piece, inLane14, within⟩)
  · exact lane03_15_covers (List.mem_flatten.mpr ⟨piece, inLane15, within⟩)
  · exact lane03_16_covers (List.mem_flatten.mpr ⟨piece, inLane16, within⟩)
  · exact lane03_17_covers (List.mem_flatten.mpr ⟨piece, inLane17, within⟩)
  · exact lane03_18_covers (List.mem_flatten.mpr ⟨piece, inLane18, within⟩)

#print axioms roster03_covers

end FiniteTopology.HighTarget.Shape426
