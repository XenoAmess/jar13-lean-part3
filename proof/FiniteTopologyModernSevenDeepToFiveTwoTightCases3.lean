module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

theorem onC12 (ord : StrictOrder 12 TightSplitBank.C12.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C12.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C12.mark) := by
  let target : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 116] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC12

theorem onC13 (ord : StrictOrder 12 TightSplitBank.C13.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C13.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C13.mark) := by
  let target : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 100] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 3, 4, 5, 6, 7] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC13

theorem onC14 (ord : StrictOrder 12 TightSplitBank.C14.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C14.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C14.mark) := by
  let target : StrictOrder 11 [2040, 1016, 1144, 0, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![3, 4, 5, 6, 7, 8] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC14

theorem onC15 (ord : StrictOrder 12 TightSplitBank.C15.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C15.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C15.mark) := by
  let target : StrictOrder 11 [1016, 1528, 1656, 0, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![3, 4, 5, 6, 7, 8] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC15

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
