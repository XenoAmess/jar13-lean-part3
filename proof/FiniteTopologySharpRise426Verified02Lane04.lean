module

public import FiniteTopologySharpRise426Verified02Lane04Part00
public import FiniteTopologySharpRise426Verified02Lane04Part01
public import FiniteTopologySharpRise426Verified02Lane04Part02
public import FiniteTopologySharpRise426Verified02Lane04Part03
public import FiniteTopologySharpRise426Verified02Lane04Part04
public import FiniteTopologySharpRise426Verified02Lane04Part05
public import FiniteTopologySharpRise426Verified02Lane04Part06
public import FiniteTopologySharpRise426Verified02Lane04Part07
public import FiniteTopologySharpRise426Verified02Lane04Part08
public import FiniteTopologySharpRise426Verified02Lane04Part09
public import FiniteTopologySharpRise426Verified02Lane04Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane02_04_covers {r : Rows} (inside : r ∈ Shape426Light.lane02_04.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane02_04, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for02_04_00_covers within00
  · exact for02_04_01_covers within01
  · exact for02_04_02_covers within02
  · exact for02_04_03_covers within03
  · exact for02_04_04_covers within04
  · exact for02_04_05_covers within05
  · exact for02_04_06_covers within06
  · exact for02_04_07_covers within07
  · exact for02_04_08_covers within08
  · exact for02_04_09_covers within09
  · exact for02_04_10_covers within10
  · exact for02_04_11_covers within11
  · exact for02_04_12_covers within12
  · exact for02_04_13_covers within13
  · exact for02_04_14_covers within14
  · exact for02_04_15_covers within15
  · exact for02_04_16_covers within16
  · exact for02_04_17_covers within17
  · exact for02_04_18_covers within18
  · exact for02_04_19_covers within19
  · exact for02_04_20_covers within20
  · exact for02_04_21_covers within21
  · exact for02_04_22_covers within22
  · exact for02_04_23_covers within23
  · exact for02_04_24_covers within24
  · exact for02_04_25_covers within25
  · exact for02_04_26_covers within26
  · exact for02_04_27_covers within27
  · exact for02_04_28_covers within28
  · exact for02_04_29_covers within29
  · exact for02_04_30_covers within30
  · exact for02_04_31_covers within31

#print axioms lane02_04_covers

end FiniteTopology.HighTarget.Shape426
