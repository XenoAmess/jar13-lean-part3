module

public import FiniteTopologySharpRise426Verified03Lane18Part00
public import FiniteTopologySharpRise426Verified03Lane18Part01
public import FiniteTopologySharpRise426Verified03Lane18Part02
public import FiniteTopologySharpRise426Verified03Lane18Part03

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane03_18_covers {r : Rows} (inside : r ∈ Shape426Light.lane03_18.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane03_18, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09
  · exact for03_18_00_covers within00
  · exact for03_18_01_covers within01
  · exact for03_18_02_covers within02
  · exact for03_18_03_covers within03
  · exact for03_18_04_covers within04
  · exact for03_18_05_covers within05
  · exact for03_18_06_covers within06
  · exact for03_18_07_covers within07
  · exact for03_18_08_covers within08
  · exact for03_18_09_covers within09

#print axioms lane03_18_covers

end FiniteTopology.HighTarget.Shape426
