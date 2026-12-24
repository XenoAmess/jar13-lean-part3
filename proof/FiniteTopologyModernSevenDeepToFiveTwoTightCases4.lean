module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

theorem onC16 (ord : StrictOrder 12 TightSplitBank.C16.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C16.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C16.mark) := by
  let target : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 12, 500] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC16

theorem onC17 (ord : StrictOrder 12 TightSplitBank.C17.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C17.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C17.mark) := by
  let target : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 28, 484] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC17

theorem onC18 (ord : StrictOrder 12 TightSplitBank.C18.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C18.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C18.mark) := by
  let target : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 60, 452] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC18

theorem onC19 (ord : StrictOrder 12 TightSplitBank.C19.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C19.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C19.mark) := by
  let target : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 124, 388] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC19

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
