module

public import FiniteTopologySharpRise426Verified08Lane01Part00
public import FiniteTopologySharpRise426Verified08Lane01Part01
public import FiniteTopologySharpRise426Verified08Lane01Part02
public import FiniteTopologySharpRise426Verified08Lane01Part03
public import FiniteTopologySharpRise426Verified08Lane01Part04
public import FiniteTopologySharpRise426Verified08Lane01Part05
public import FiniteTopologySharpRise426Verified08Lane01Part06
public import FiniteTopologySharpRise426Verified08Lane01Part07
public import FiniteTopologySharpRise426Verified08Lane01Part08

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane08_01_covers {r : Rows} (inside : r ∈ Shape426Light.lane08_01.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane08_01, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24
  · exact for08_01_00_covers within00
  · exact for08_01_01_covers within01
  · exact for08_01_02_covers within02
  · exact for08_01_03_covers within03
  · exact for08_01_04_covers within04
  · exact for08_01_05_covers within05
  · exact for08_01_06_covers within06
  · exact for08_01_07_covers within07
  · exact for08_01_08_covers within08
  · exact for08_01_09_covers within09
  · exact for08_01_10_covers within10
  · exact for08_01_11_covers within11
  · exact for08_01_12_covers within12
  · exact for08_01_13_covers within13
  · exact for08_01_14_covers within14
  · exact for08_01_15_covers within15
  · exact for08_01_16_covers within16
  · exact for08_01_17_covers within17
  · exact for08_01_18_covers within18
  · exact for08_01_19_covers within19
  · exact for08_01_20_covers within20
  · exact for08_01_21_covers within21
  · exact for08_01_22_covers within22
  · exact for08_01_23_covers within23
  · exact for08_01_24_covers within24

#print axioms lane08_01_covers

end FiniteTopology.HighTarget.Shape426
