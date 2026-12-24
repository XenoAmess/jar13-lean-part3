module

public import FiniteTopologySharpRise426Verified01Lane01Part00
public import FiniteTopologySharpRise426Verified01Lane01Part01
public import FiniteTopologySharpRise426Verified01Lane01Part02
public import FiniteTopologySharpRise426Verified01Lane01Part03
public import FiniteTopologySharpRise426Verified01Lane01Part04
public import FiniteTopologySharpRise426Verified01Lane01Part05
public import FiniteTopologySharpRise426Verified01Lane01Part06
public import FiniteTopologySharpRise426Verified01Lane01Part07
public import FiniteTopologySharpRise426Verified01Lane01Part08
public import FiniteTopologySharpRise426Verified01Lane01Part09
public import FiniteTopologySharpRise426Verified01Lane01Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane01_01_covers {r : Rows} (inside : r ∈ Shape426Light.lane01_01.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane01_01, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for01_01_00_covers within00
  · exact for01_01_01_covers within01
  · exact for01_01_02_covers within02
  · exact for01_01_03_covers within03
  · exact for01_01_04_covers within04
  · exact for01_01_05_covers within05
  · exact for01_01_06_covers within06
  · exact for01_01_07_covers within07
  · exact for01_01_08_covers within08
  · exact for01_01_09_covers within09
  · exact for01_01_10_covers within10
  · exact for01_01_11_covers within11
  · exact for01_01_12_covers within12
  · exact for01_01_13_covers within13
  · exact for01_01_14_covers within14
  · exact for01_01_15_covers within15
  · exact for01_01_16_covers within16
  · exact for01_01_17_covers within17
  · exact for01_01_18_covers within18
  · exact for01_01_19_covers within19
  · exact for01_01_20_covers within20
  · exact for01_01_21_covers within21
  · exact for01_01_22_covers within22
  · exact for01_01_23_covers within23
  · exact for01_01_24_covers within24
  · exact for01_01_25_covers within25
  · exact for01_01_26_covers within26
  · exact for01_01_27_covers within27
  · exact for01_01_28_covers within28
  · exact for01_01_29_covers within29
  · exact for01_01_30_covers within30
  · exact for01_01_31_covers within31

#print axioms lane01_01_covers

end FiniteTopology.HighTarget.Shape426
