module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

theorem onC20 (ord : StrictOrder 12 TightSplitBank.C20.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C20.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C20.mark) := by
  let target : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 252, 260] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC20

theorem onC21 (ord : StrictOrder 12 TightSplitBank.C21.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C21.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C21.mark) := by
  let target : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 260, 504] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC21

theorem onC22 (ord : StrictOrder 12 TightSplitBank.C22.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C22.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C22.mark) := by
  let target : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 268, 496] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC22

theorem onC23 (ord : StrictOrder 12 TightSplitBank.C23.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C23.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C23.mark) := by
  let target : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 284, 480] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC23

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
