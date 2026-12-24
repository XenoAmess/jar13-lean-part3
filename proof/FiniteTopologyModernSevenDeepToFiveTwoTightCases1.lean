module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

theorem onC04 (ord : StrictOrder 12 TightSplitBank.C04.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C04.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C04.mark) := by
  let target : StrictOrder 11 [508, 124, 0, 0, 0, 0, 0, 0, 0, 132, 380] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 8] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC04

theorem onC05 (ord : StrictOrder 12 TightSplitBank.C05.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C05.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C05.mark) := by
  let target : StrictOrder 11 [508, 124, 0, 0, 0, 0, 0, 0, 0, 132, 504] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC05

theorem onC06 (ord : StrictOrder 12 TightSplitBank.C06.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C06.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C06.mark) := by
  let model := TwelveDeepSevenRows.order 1
  let labels := checkedLabeling ord model ![11, 1, 2, 10, 9, 6, 7, 8, 5, 4, 0, 3] (by decide +kernel) (by decide +kernel)
  have exactMark : labels TightSplitBank.C06.mark = (Fin.last 11 : Fin 12) := by rfl
  letI : Finite ((ofRows model (Fin.last 11)).Point) := inferInstanceAs (Finite (Fin 12))
  have copy : HasAtlasProfile (ofRows model (Fin.last 11)) 7 2 5 2 :=
    actual.of_orderIso labels exactMark
  exact False.elim (target_depth_one_denies_two _ Target01.actual copy)

#print axioms onC06

theorem onC07 (ord : StrictOrder 12 TightSplitBank.C07.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C07.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C07.mark) := by
  let target : StrictOrder 11 [508, 124, 0, 0, 0, 0, 0, 0, 0, 140, 496] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC07

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
