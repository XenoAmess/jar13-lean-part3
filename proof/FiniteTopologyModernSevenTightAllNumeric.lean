module

public import FiniteTopologyModernSevenTightSplitRoutes00
public import FiniteTopologyModernSevenTightSplitRoutes01
public import FiniteTopologyModernSevenTightSplitRoutes02
public import FiniteTopologyModernSevenTightSplitRoutes03
public import FiniteTopologyModernSevenTightSplitRoutes04
public import FiniteTopologyModernSevenTightSplitRoutes05
public import FiniteTopologyModernSevenTightSplitRoutes06
public import FiniteTopologyModernSevenTightSplitRoutes07
public import FiniteTopologyModernSevenTightSplitRoutes08
public import FiniteTopologyModernSevenTightSplitRoutes09

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

/-- The numerical split family for all deep extremal seeds has only
the three published actual endpoint representatives. -/
theorem all_numeric_deep_seven_splits {r : Nat} (lo : 5 ≤ r) (hi : r ≤ 7)
    (mark : Fin 10) {masks : Nat × Nat} (mem : masks ∈ splitPairs r mark)
    (ord : StrictOrder 12 (splitOrderRows r mark masks))
    (actual : HasAtlasProfile (ofRows ord mark.castSucc.castSucc) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark.castSucc.castSucc) slot := by
  interval_cases r
  · fin_cases mark
    · exact splitResultr5m0 mem ord actual
    · exact splitResultr5m1 mem ord actual
    · exact splitResultr5m2 mem ord actual
    · exact splitResultr5m3 mem ord actual
    · exact splitResultr5m4 mem ord actual
    · exact splitResultr5m5 mem ord actual
    · exact splitResultr5m6 mem ord actual
    · exact splitResultr5m7 mem ord actual
    · have empty : splitPairs 5 8 = [] := by decide +kernel
      change masks ∈ splitPairs 5 (8 : Fin 10) at mem
      rw [empty] at mem
      exact (List.not_mem_nil mem).elim
    · have empty : splitPairs 5 9 = [] := by decide +kernel
      change masks ∈ splitPairs 5 (9 : Fin 10) at mem
      rw [empty] at mem
      exact (List.not_mem_nil mem).elim
  · fin_cases mark
    · exact splitResultr6m0 mem ord actual
    · exact splitResultr6m1 mem ord actual
    · exact splitResultr6m2 mem ord actual
    · exact splitResultr6m3 mem ord actual
    · exact splitResultr6m4 mem ord actual
    · exact splitResultr6m5 mem ord actual
    · exact splitResultr6m6 mem ord actual
    · exact splitResultr6m7 mem ord actual
    · exact splitResultr6m8 mem ord actual
    · have empty : splitPairs 6 9 = [] := by decide +kernel
      change masks ∈ splitPairs 6 (9 : Fin 10) at mem
      rw [empty] at mem
      exact (List.not_mem_nil mem).elim
  · fin_cases mark
    · exact splitResultr7m0 mem ord actual
    · exact splitResultr7m1 mem ord actual
    · exact splitResultr7m2 mem ord actual
    · exact splitResultr7m3 mem ord actual
    · exact splitResultr7m4 mem ord actual
    · exact splitResultr7m5 mem ord actual
    · exact splitResultr7m6 mem ord actual
    · exact splitResultr7m7 mem ord actual
    · exact splitResultr7m8 mem ord actual
    · exact splitResultr7m9 mem ord actual

#print axioms all_numeric_deep_seven_splits

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
