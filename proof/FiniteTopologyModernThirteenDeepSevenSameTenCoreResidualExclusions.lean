module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreTargetExclusionSupport
public import FiniteTopologyThirteenDeepSevenDeepSevenTarget026FacetNoFirst
public import FiniteTopologyThirteenDeepSevenDeepSevenTarget056FacetNoFirst

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 30000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

namespace TenCoreExcluded26

def rows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 268, 828, 972, 4092]

theorem excluded (ord : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows ord 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 FiniteTopology.DeepEightStrictDrop.DeepSevenTarget026.rows := FiniteTopology.DeepEightStrictDrop.DeepSevenTarget026.order
  have profile := survivor_profile_of_actual ord core 12 (by decide +kernel) actual
  exact FiniteTopology.DeepEightStrictDrop.DeepSevenTarget026.deny_first (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded26

namespace TenCoreExcluded56

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 572, 716, 3836]

theorem excluded (ord : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows ord 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 FiniteTopology.DeepEightStrictDrop.DeepSevenTarget056.rows := FiniteTopology.DeepEightStrictDrop.DeepSevenTarget056.order
  have profile := survivor_profile_of_actual ord core 12 (by decide +kernel) actual
  exact FiniteTopology.DeepEightStrictDrop.DeepSevenTarget056.deny_first (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded56

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
