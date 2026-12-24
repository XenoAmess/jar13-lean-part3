module

public import FiniteTopologySharpRise426Verified00Lane00Part00
public import FiniteTopologySharpRise426Verified00Lane00Part01
public import FiniteTopologySharpRise426Verified00Lane00Part02
public import FiniteTopologySharpRise426Verified00Lane00Part03
public import FiniteTopologySharpRise426Verified00Lane00Part04
public import FiniteTopologySharpRise426Verified00Lane00Part05
public import FiniteTopologySharpRise426Verified00Lane00Part06
public import FiniteTopologySharpRise426Verified00Lane00Part07
public import FiniteTopologySharpRise426Verified00Lane00Part08
public import FiniteTopologySharpRise426Verified00Lane00Part09
public import FiniteTopologySharpRise426Verified00Lane00Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane00_00_covers {r : Rows} (inside : r ∈ Shape426Light.lane00_00.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane00_00, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for00_00_00_covers within00
  · exact for00_00_01_covers within01
  · exact for00_00_02_covers within02
  · exact for00_00_03_covers within03
  · exact for00_00_04_covers within04
  · exact for00_00_05_covers within05
  · exact for00_00_06_covers within06
  · exact for00_00_07_covers within07
  · exact for00_00_08_covers within08
  · exact for00_00_09_covers within09
  · exact for00_00_10_covers within10
  · exact for00_00_11_covers within11
  · exact for00_00_12_covers within12
  · exact for00_00_13_covers within13
  · exact for00_00_14_covers within14
  · exact for00_00_15_covers within15
  · exact for00_00_16_covers within16
  · exact for00_00_17_covers within17
  · exact for00_00_18_covers within18
  · exact for00_00_19_covers within19
  · exact for00_00_20_covers within20
  · exact for00_00_21_covers within21
  · exact for00_00_22_covers within22
  · exact for00_00_23_covers within23
  · exact for00_00_24_covers within24
  · exact for00_00_25_covers within25
  · exact for00_00_26_covers within26
  · exact for00_00_27_covers within27
  · exact for00_00_28_covers within28
  · exact for00_00_29_covers within29
  · exact for00_00_30_covers within30
  · exact for00_00_31_covers within31

#print axioms lane00_00_covers

end FiniteTopology.HighTarget.Shape426
