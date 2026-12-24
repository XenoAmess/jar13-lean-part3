module

public import FiniteTopologySharpRise426Verified00Lane02Part00

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane00_02_covers {r : Rows} (inside : r ∈ Shape426Light.lane00_02.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane00_02, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02
  · exact for00_02_00_covers within00
  · exact for00_02_01_covers within01
  · exact for00_02_02_covers within02

#print axioms lane00_02_covers

end FiniteTopology.HighTarget.Shape426
