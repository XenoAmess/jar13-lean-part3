module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

theorem onC08 (ord : StrictOrder 12 TightSplitBank.C08.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C08.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C08.mark) := by
  let model := TwelveDeepSevenRows.order 4
  let labels := checkedLabeling ord model ![11, 1, 2, 10, 6, 7, 8, 9, 4, 5, 3, 0] (by decide +kernel) (by decide +kernel)
  have exactMark : labels TightSplitBank.C08.mark = (Fin.last 11 : Fin 12) := by rfl
  letI : Finite ((ofRows model (Fin.last 11)).Point) := inferInstanceAs (Finite (Fin 12))
  have copy : HasAtlasProfile (ofRows model (Fin.last 11)) 7 2 5 2 :=
    actual.of_orderIso labels exactMark
  exact False.elim (target_depth_one_denies_two _ Target04.actual copy)

#print axioms onC08

theorem onC09 (ord : StrictOrder 12 TightSplitBank.C09.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C09.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C09.mark) := by
  let target : StrictOrder 11 [508, 124, 0, 0, 0, 0, 0, 0, 0, 156, 480] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC09

theorem onC10 (ord : StrictOrder 12 TightSplitBank.C10.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C10.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C10.mark) := by
  let target : StrictOrder 11 [508, 124, 0, 0, 0, 0, 0, 0, 0, 188, 448] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC10

theorem onC11 (ord : StrictOrder 12 TightSplitBank.C11.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C11.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C11.mark) := by
  let target : StrictOrder 11 [508, 124, 0, 0, 0, 0, 0, 0, 0, 252, 384] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC11

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
