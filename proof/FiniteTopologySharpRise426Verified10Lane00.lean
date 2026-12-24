module

public import FiniteTopologySharpRise426Verified10Lane00Part00
public import FiniteTopologySharpRise426Verified10Lane00Part01

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane10_00_covers {r : Rows} (inside : r ∈ Shape426Light.lane10_00.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane10_00, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03
  · exact for10_00_00_covers within00
  · exact for10_00_01_covers within01
  · exact for10_00_02_covers within02
  · exact for10_00_03_covers within03

#print axioms lane10_00_covers

end FiniteTopology.HighTarget.Shape426
