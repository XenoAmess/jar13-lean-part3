module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank

namespace C24

def rows : Rows := [1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 488]

def mark : Fin 12 := 2

private def survivorRows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 244]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 244] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C24

namespace C25

def rows : Rows := [1016, 1016, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 456]

def mark : Fin 12 := 2

private def survivorRows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 228]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 228] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C25

namespace C26

def rows : Rows := [4088, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 8]

def mark : Fin 12 := 3

private def survivorRows : Rows := [2040, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [2040, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C26

namespace C27

def rows : Rows := [2040, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 8]

def mark : Fin 12 := 3

private def survivorRows : Rows := [1016, 1528, 1784, 0, 0, 0, 0, 0, 0, 0, 0]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [1016, 1528, 1784, 0, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C27

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank
