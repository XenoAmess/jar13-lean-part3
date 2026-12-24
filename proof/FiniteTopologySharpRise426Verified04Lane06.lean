module

public import FiniteTopologySharpRise426Verified04Lane06Part00
public import FiniteTopologySharpRise426Verified04Lane06Part01
public import FiniteTopologySharpRise426Verified04Lane06Part02
public import FiniteTopologySharpRise426Verified04Lane06Part03
public import FiniteTopologySharpRise426Verified04Lane06Part04
public import FiniteTopologySharpRise426Verified04Lane06Part05
public import FiniteTopologySharpRise426Verified04Lane06Part06
public import FiniteTopologySharpRise426Verified04Lane06Part07
public import FiniteTopologySharpRise426Verified04Lane06Part08
public import FiniteTopologySharpRise426Verified04Lane06Part09
public import FiniteTopologySharpRise426Verified04Lane06Part10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem lane04_06_covers {r : Rows} (inside : r ∈ Shape426Light.lane04_06.flatten) : HasCheckedRow r := by
  simp only [Shape426Light.lane04_06, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, or_assoc] at inside
  rcases inside with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10 | within11 | within12 | within13 | within14 | within15 | within16 | within17 | within18 | within19 | within20 | within21 | within22 | within23 | within24 | within25 | within26 | within27 | within28 | within29 | within30 | within31
  · exact for04_06_00_covers within00
  · exact for04_06_01_covers within01
  · exact for04_06_02_covers within02
  · exact for04_06_03_covers within03
  · exact for04_06_04_covers within04
  · exact for04_06_05_covers within05
  · exact for04_06_06_covers within06
  · exact for04_06_07_covers within07
  · exact for04_06_08_covers within08
  · exact for04_06_09_covers within09
  · exact for04_06_10_covers within10
  · exact for04_06_11_covers within11
  · exact for04_06_12_covers within12
  · exact for04_06_13_covers within13
  · exact for04_06_14_covers within14
  · exact for04_06_15_covers within15
  · exact for04_06_16_covers within16
  · exact for04_06_17_covers within17
  · exact for04_06_18_covers within18
  · exact for04_06_19_covers within19
  · exact for04_06_20_covers within20
  · exact for04_06_21_covers within21
  · exact for04_06_22_covers within22
  · exact for04_06_23_covers within23
  · exact for04_06_24_covers within24
  · exact for04_06_25_covers within25
  · exact for04_06_26_covers within26
  · exact for04_06_27_covers within27
  · exact for04_06_28_covers within28
  · exact for04_06_29_covers within29
  · exact for04_06_30_covers within30
  · exact for04_06_31_covers within31

#print axioms lane04_06_covers

end FiniteTopology.HighTarget.Shape426
