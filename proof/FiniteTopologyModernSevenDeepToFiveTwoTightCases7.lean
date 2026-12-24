module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

theorem onC28 (ord : StrictOrder 12 TightSplitBank.C28.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C28.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C28.mark) := by
  let target : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 500] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC28

theorem onC29 (ord : StrictOrder 12 TightSplitBank.C29.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C29.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C29.mark) := by
  let target : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 484] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC29

theorem onC30 (ord : StrictOrder 12 TightSplitBank.C30.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C30.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C30.mark) := by
  let target : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 60, 452] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC30

theorem onC31 (ord : StrictOrder 12 TightSplitBank.C31.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C31.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C31.mark) := by
  let target : StrictOrder 11 [2040, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![3, 4, 5, 6, 7, 8] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC31

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
