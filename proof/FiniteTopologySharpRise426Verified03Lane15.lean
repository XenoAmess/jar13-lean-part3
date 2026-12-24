module

public import FiniteTopologySharpRise426Verified03Lane15Part00
public import FiniteTopologySharpRise426Verified03Lane15Part01
public import FiniteTopologySharpRise426Verified03Lane15Part02
public import FiniteTopologySharpRise426Verified03Lane15Part03
public import FiniteTopologySharpRise426Verified03Lane15Part04
public import FiniteTopologySharpRise426Verified03Lane15Part05
public import FiniteTopologySharpRise426Verified03Lane15Part06
public import FiniteTopologySharpRise426Verified03Lane15Part07
public import FiniteTopologySharpRise426Verified03Lane15Part08
public import FiniteTopologySharpRise426Verified03Lane15Part09
public import FiniteTopologySharpRise426Verified03Lane15Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane03_15_covers {r : Rows} (inside : r ∈ Shape426Light.lane03_15.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane03_15, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for03_15_00_covers within00
  · exact for03_15_01_covers within01
  · exact for03_15_02_covers within02
  · exact for03_15_03_covers within03
  · exact for03_15_04_covers within04
  · exact for03_15_05_covers within05
  · exact for03_15_06_covers within06
  · exact for03_15_07_covers within07
  · exact for03_15_08_covers within08
  · exact for03_15_09_covers within09
  · exact for03_15_10_covers within10
  · exact for03_15_11_covers within11
  · exact for03_15_12_covers within12
  · exact for03_15_13_covers within13
  · exact for03_15_14_covers within14
  · exact for03_15_15_covers within15
  · exact for03_15_16_covers within16
  · exact for03_15_17_covers within17
  · exact for03_15_18_covers within18
  · exact for03_15_19_covers within19
  · exact for03_15_20_covers within20
  · exact for03_15_21_covers within21
  · exact for03_15_22_covers within22
  · exact for03_15_23_covers within23
  · exact for03_15_24_covers within24
  · exact for03_15_25_covers within25
  · exact for03_15_26_covers within26
  · exact for03_15_27_covers within27
  · exact for03_15_28_covers within28
  · exact for03_15_29_covers within29
  · exact for03_15_30_covers within30
  · exact for03_15_31_covers within31

#print axioms lane03_15_covers

end FiniteTopology.HighTarget.Shape426
