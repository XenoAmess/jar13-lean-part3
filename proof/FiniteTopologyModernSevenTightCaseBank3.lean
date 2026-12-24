module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank

namespace C12

def rows : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 24, 232]

def mark : Fin 12 := 2

theorem result (ord : StrictOrder 12 rows)
    (_ : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let model := TwelveDeepSevenRows.order 27
  let perm : Fin 12 → Fin 12 := ![1, 2, 11, 10, 9, 6, 7, 8, 4, 5, 0, 3]
  let labels := checkedLabeling ord model perm (by decide +kernel) (by decide +kernel)
  have pinned : labels mark = (Fin.last 11 : Fin 12) := by rfl
  refine ⟨1,labels.symm,?_⟩
  exact labels.symm_apply_eq.mpr pinned.symm

#print axioms result

end C12

namespace C13

def rows : Rows := [1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 56, 200]

def mark : Fin 12 := 2

theorem result (ord : StrictOrder 12 rows)
    (_ : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let model := TwelveDeepSevenRows.order 28
  let perm : Fin 12 → Fin 12 := ![1, 2, 11, 10, 8, 9, 6, 7, 4, 5, 0, 3]
  let labels := checkedLabeling ord model perm (by decide +kernel) (by decide +kernel)
  have pinned : labels mark = (Fin.last 11 : Fin 12) := by rfl
  refine ⟨2,labels.symm,?_⟩
  exact labels.symm_apply_eq.mpr pinned.symm

#print axioms result

end C13

namespace C14

def rows : Rows := [4088, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 8]

def mark : Fin 12 := 3

theorem result (ord : StrictOrder 12 rows)
    (_ : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let model := TwelveDeepSevenRows.order 26
  let perm : Fin 12 → Fin 12 := ![3, 2, 1, 11, 6, 7, 8, 9, 4, 5, 0, 10]
  let labels := checkedLabeling ord model perm (by decide +kernel) (by decide +kernel)
  have pinned : labels mark = (Fin.last 11 : Fin 12) := by rfl
  refine ⟨0,labels.symm,?_⟩
  exact labels.symm_apply_eq.mpr pinned.symm

#print axioms result

end C14

namespace C15

def rows : Rows := [2040, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 8]

def mark : Fin 12 := 3

private def survivorRows : Rows := [1016, 1528, 1656, 0, 0, 0, 0, 0, 0, 0, 0]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3] [([0],3), ([1],3), ([2],3), ([0, 1, 2, 3],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4] [([0],4), ([1],4), ([2],4), ([0, 1, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],5), ([1],5), ([2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 9] [([1],7), ([2],9), ([1, 7],0), ([0, 1, 7],9), ([0, 1, 2, 7, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8, 10] [([0],8), ([2],10), ([0, 8],1), ([0, 1, 8],10), ([0, 1, 2, 8, 10],1), ([0, 1, 2, 8, 10],3), ([0, 1, 2, 8, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C15

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank
