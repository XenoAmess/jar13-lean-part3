module

public import FiniteTopologySharpRise426Verified03Lane17Part00
public import FiniteTopologySharpRise426Verified03Lane17Part01
public import FiniteTopologySharpRise426Verified03Lane17Part02
public import FiniteTopologySharpRise426Verified03Lane17Part03
public import FiniteTopologySharpRise426Verified03Lane17Part04
public import FiniteTopologySharpRise426Verified03Lane17Part05
public import FiniteTopologySharpRise426Verified03Lane17Part06
public import FiniteTopologySharpRise426Verified03Lane17Part07
public import FiniteTopologySharpRise426Verified03Lane17Part08
public import FiniteTopologySharpRise426Verified03Lane17Part09
public import FiniteTopologySharpRise426Verified03Lane17Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane03_17_covers {r : Rows} (inside : r ∈ Shape426Light.lane03_17.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane03_17, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for03_17_00_covers within00
  · exact for03_17_01_covers within01
  · exact for03_17_02_covers within02
  · exact for03_17_03_covers within03
  · exact for03_17_04_covers within04
  · exact for03_17_05_covers within05
  · exact for03_17_06_covers within06
  · exact for03_17_07_covers within07
  · exact for03_17_08_covers within08
  · exact for03_17_09_covers within09
  · exact for03_17_10_covers within10
  · exact for03_17_11_covers within11
  · exact for03_17_12_covers within12
  · exact for03_17_13_covers within13
  · exact for03_17_14_covers within14
  · exact for03_17_15_covers within15
  · exact for03_17_16_covers within16
  · exact for03_17_17_covers within17
  · exact for03_17_18_covers within18
  · exact for03_17_19_covers within19
  · exact for03_17_20_covers within20
  · exact for03_17_21_covers within21
  · exact for03_17_22_covers within22
  · exact for03_17_23_covers within23
  · exact for03_17_24_covers within24
  · exact for03_17_25_covers within25
  · exact for03_17_26_covers within26
  · exact for03_17_27_covers within27
  · exact for03_17_28_covers within28
  · exact for03_17_29_covers within29
  · exact for03_17_30_covers within30
  · exact for03_17_31_covers within31

#print axioms lane03_17_covers

end FiniteTopology.HighTarget.Shape426
