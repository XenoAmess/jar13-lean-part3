module

public import FiniteTopologySharpRise426Verified09Lane00Part00
public import FiniteTopologySharpRise426Verified09Lane00Part01
public import FiniteTopologySharpRise426Verified09Lane00Part02
public import FiniteTopologySharpRise426Verified09Lane00Part03
public import FiniteTopologySharpRise426Verified09Lane00Part04

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane09_00_covers {r : Rows} (inside : r ∈ Shape426Light.lane09_00.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane09_00, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13
  · exact for09_00_00_covers within00
  · exact for09_00_01_covers within01
  · exact for09_00_02_covers within02
  · exact for09_00_03_covers within03
  · exact for09_00_04_covers within04
  · exact for09_00_05_covers within05
  · exact for09_00_06_covers within06
  · exact for09_00_07_covers within07
  · exact for09_00_08_covers within08
  · exact for09_00_09_covers within09
  · exact for09_00_10_covers within10
  · exact for09_00_11_covers within11
  · exact for09_00_12_covers within12
  · exact for09_00_13_covers within13

#print axioms lane09_00_covers

end FiniteTopology.HighTarget.Shape426
