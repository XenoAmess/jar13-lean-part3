module

public import FiniteTopologySharpRise426Verified03Lane16Part00
public import FiniteTopologySharpRise426Verified03Lane16Part01
public import FiniteTopologySharpRise426Verified03Lane16Part02
public import FiniteTopologySharpRise426Verified03Lane16Part03
public import FiniteTopologySharpRise426Verified03Lane16Part04
public import FiniteTopologySharpRise426Verified03Lane16Part05
public import FiniteTopologySharpRise426Verified03Lane16Part06
public import FiniteTopologySharpRise426Verified03Lane16Part07
public import FiniteTopologySharpRise426Verified03Lane16Part08
public import FiniteTopologySharpRise426Verified03Lane16Part09
public import FiniteTopologySharpRise426Verified03Lane16Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane03_16_covers {r : Rows} (inside : r ∈ Shape426Light.lane03_16.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane03_16, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for03_16_00_covers within00
  · exact for03_16_01_covers within01
  · exact for03_16_02_covers within02
  · exact for03_16_03_covers within03
  · exact for03_16_04_covers within04
  · exact for03_16_05_covers within05
  · exact for03_16_06_covers within06
  · exact for03_16_07_covers within07
  · exact for03_16_08_covers within08
  · exact for03_16_09_covers within09
  · exact for03_16_10_covers within10
  · exact for03_16_11_covers within11
  · exact for03_16_12_covers within12
  · exact for03_16_13_covers within13
  · exact for03_16_14_covers within14
  · exact for03_16_15_covers within15
  · exact for03_16_16_covers within16
  · exact for03_16_17_covers within17
  · exact for03_16_18_covers within18
  · exact for03_16_19_covers within19
  · exact for03_16_20_covers within20
  · exact for03_16_21_covers within21
  · exact for03_16_22_covers within22
  · exact for03_16_23_covers within23
  · exact for03_16_24_covers within24
  · exact for03_16_25_covers within25
  · exact for03_16_26_covers within26
  · exact for03_16_27_covers within27
  · exact for03_16_28_covers within28
  · exact for03_16_29_covers within29
  · exact for03_16_30_covers within30
  · exact for03_16_31_covers within31

#print axioms lane03_16_covers

end FiniteTopology.HighTarget.Shape426
