module

public import FiniteTopologySharpRise426Verified02Lane07Part00
public import FiniteTopologySharpRise426Verified02Lane07Part01
public import FiniteTopologySharpRise426Verified02Lane07Part02
public import FiniteTopologySharpRise426Verified02Lane07Part03
public import FiniteTopologySharpRise426Verified02Lane07Part04
public import FiniteTopologySharpRise426Verified02Lane07Part05
public import FiniteTopologySharpRise426Verified02Lane07Part06
public import FiniteTopologySharpRise426Verified02Lane07Part07
public import FiniteTopologySharpRise426Verified02Lane07Part08
public import FiniteTopologySharpRise426Verified02Lane07Part09
public import FiniteTopologySharpRise426Verified02Lane07Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane02_07_covers {r : Rows} (inside : r ∈ Shape426Light.lane02_07.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane02_07, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for02_07_00_covers within00
  · exact for02_07_01_covers within01
  · exact for02_07_02_covers within02
  · exact for02_07_03_covers within03
  · exact for02_07_04_covers within04
  · exact for02_07_05_covers within05
  · exact for02_07_06_covers within06
  · exact for02_07_07_covers within07
  · exact for02_07_08_covers within08
  · exact for02_07_09_covers within09
  · exact for02_07_10_covers within10
  · exact for02_07_11_covers within11
  · exact for02_07_12_covers within12
  · exact for02_07_13_covers within13
  · exact for02_07_14_covers within14
  · exact for02_07_15_covers within15
  · exact for02_07_16_covers within16
  · exact for02_07_17_covers within17
  · exact for02_07_18_covers within18
  · exact for02_07_19_covers within19
  · exact for02_07_20_covers within20
  · exact for02_07_21_covers within21
  · exact for02_07_22_covers within22
  · exact for02_07_23_covers within23
  · exact for02_07_24_covers within24
  · exact for02_07_25_covers within25
  · exact for02_07_26_covers within26
  · exact for02_07_27_covers within27
  · exact for02_07_28_covers within28
  · exact for02_07_29_covers within29
  · exact for02_07_30_covers within30
  · exact for02_07_31_covers within31

#print axioms lane02_07_covers

end FiniteTopology.HighTarget.Shape426
