module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank

namespace C28

def rows : Rows := [4088, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 24, 1000]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 500]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 500] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C28

namespace C29

def rows : Rows := [4088, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 56, 968]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 484]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 484] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C29

namespace C30

def rows : Rows := [4088, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 120, 904]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 60, 452]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [508, 508, 0, 0, 0, 0, 0, 0, 0, 60, 452] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C30

namespace C31

def rows : Rows := [4088, 2040, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 8]

def mark : Fin 12 := 3

private def survivorRows : Rows := [2040, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [2040, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C31

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank
