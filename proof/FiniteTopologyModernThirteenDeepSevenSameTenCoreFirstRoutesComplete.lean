module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstAnchor5_0
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstAnchor5_5
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstAnchor6_0
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstAnchor6_5
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstAnchor7_0
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstAnchor7_5
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000


def indices (r : Nat) (w : Fin 10) : List Nat :=
  if h : r - 5 < 3 then (#v[#v[indices5_0, indices5_1, indices5_2, indices5_3, indices5_4, indices5_5, indices5_6, indices5_7, indices5_8, indices5_9], #v[indices6_0, indices6_1, indices6_2, indices6_3, indices6_4, indices6_5, indices6_6, indices6_7, indices6_8, indices6_9], #v[indices7_0, indices7_1, indices7_2, indices7_3, indices7_4, indices7_5, indices7_6, indices7_7, indices7_8, indices7_9]] : Vector (Vector (List Nat) 10) 3).get ⟨r-5,h⟩ |>.get w
  else []

theorem anchor_complete (r : Nat) (floor : 5 ≤ r) (bound : r ≤ 7) (w : Fin 10) :
    let seed := rowsForSeed 7 r
    (beatInsertionDescriptorsAt 10 seed w).map (appendDownUp 10 seed) = inputRows (indices r w) := by
  interval_cases r
  · fin_cases w
    · exact at5_0
    · exact at5_1
    · exact at5_2
    · exact at5_3
    · exact at5_4
    · exact at5_5
    · exact at5_6
    · exact at5_7
    · exact at5_8
    · exact at5_9
  · fin_cases w
    · exact at6_0
    · exact at6_1
    · exact at6_2
    · exact at6_3
    · exact at6_4
    · exact at6_5
    · exact at6_6
    · exact at6_7
    · exact at6_8
    · exact at6_9
  · fin_cases w
    · exact at7_0
    · exact at7_1
    · exact at7_2
    · exact at7_3
    · exact at7_4
    · exact at7_5
    · exact at7_6
    · exact at7_7
    · exact at7_8
    · exact at7_9

theorem complete : FirstIntermediateRoutes models := by
  intro r floor bound d present ord
  obtain ⟨w,atAnchor⟩ := mem_beatInsertionDescriptors_iff_exists_at.mp present
  have included : appendDownUp 10 (rowsForSeed 7 r) d ∈
      (beatInsertionDescriptorsAt 10 (rowsForSeed 7 r) w).map (appendDownUp 10 (rowsForSeed 7 r)) :=
    List.mem_map.mpr ⟨d,atAnchor,rfl⟩
  rw [anchor_complete r floor bound w] at included
  exact ordinary_routed_by_lookup lookup (indices r w) included ord

#print axioms anchor_complete
#print axioms complete

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute
