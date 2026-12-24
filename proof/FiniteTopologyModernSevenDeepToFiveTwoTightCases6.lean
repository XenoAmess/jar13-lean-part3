module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

theorem onC24 (ord : StrictOrder 12 TightSplitBank.C24.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C24.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C24.mark) := by
  let target : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 244] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC24

theorem onC25 (ord : StrictOrder 12 TightSplitBank.C25.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C25.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C25.mark) := by
  let target : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 228] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC25

theorem onC26 (ord : StrictOrder 12 TightSplitBank.C26.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C26.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C26.mark) := by
  let target : StrictOrder 11 [2040, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![3, 4, 5, 6, 7, 8] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC26

theorem onC27 (ord : StrictOrder 12 TightSplitBank.C27.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C27.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C27.mark) := by
  let target : StrictOrder 11 [1016, 1528, 1784, 0, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![3, 4, 5, 6, 7, 8] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC27

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
