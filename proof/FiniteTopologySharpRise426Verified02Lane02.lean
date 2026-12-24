module

public import FiniteTopologySharpRise426Verified02Lane02Part00
public import FiniteTopologySharpRise426Verified02Lane02Part01
public import FiniteTopologySharpRise426Verified02Lane02Part02
public import FiniteTopologySharpRise426Verified02Lane02Part03
public import FiniteTopologySharpRise426Verified02Lane02Part04
public import FiniteTopologySharpRise426Verified02Lane02Part05
public import FiniteTopologySharpRise426Verified02Lane02Part06
public import FiniteTopologySharpRise426Verified02Lane02Part07
public import FiniteTopologySharpRise426Verified02Lane02Part08
public import FiniteTopologySharpRise426Verified02Lane02Part09
public import FiniteTopologySharpRise426Verified02Lane02Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane02_02_covers {r : Rows} (inside : r ∈ Shape426Light.lane02_02.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane02_02, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for02_02_00_covers within00
  · exact for02_02_01_covers within01
  · exact for02_02_02_covers within02
  · exact for02_02_03_covers within03
  · exact for02_02_04_covers within04
  · exact for02_02_05_covers within05
  · exact for02_02_06_covers within06
  · exact for02_02_07_covers within07
  · exact for02_02_08_covers within08
  · exact for02_02_09_covers within09
  · exact for02_02_10_covers within10
  · exact for02_02_11_covers within11
  · exact for02_02_12_covers within12
  · exact for02_02_13_covers within13
  · exact for02_02_14_covers within14
  · exact for02_02_15_covers within15
  · exact for02_02_16_covers within16
  · exact for02_02_17_covers within17
  · exact for02_02_18_covers within18
  · exact for02_02_19_covers within19
  · exact for02_02_20_covers within20
  · exact for02_02_21_covers within21
  · exact for02_02_22_covers within22
  · exact for02_02_23_covers within23
  · exact for02_02_24_covers within24
  · exact for02_02_25_covers within25
  · exact for02_02_26_covers within26
  · exact for02_02_27_covers within27
  · exact for02_02_28_covers within28
  · exact for02_02_29_covers within29
  · exact for02_02_30_covers within30
  · exact for02_02_31_covers within31

#print axioms lane02_02_covers

end FiniteTopology.HighTarget.Shape426
