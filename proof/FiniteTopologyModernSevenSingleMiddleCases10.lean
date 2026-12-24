module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C100

def rows : Rows := [4088, 1976, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 1136]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 6, 10] [([0],2), ([0, 2],6), ([0, 2, 6],1), ([0, 1, 2, 6],5), ([0, 1, 2, 5, 6],10), ([0, 1, 2, 5, 6, 10],3), ([0, 1, 2, 5, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [988, 992, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C100

namespace C101

def rows : Rows := [2040, 4024, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 1072]
def mark : Fin 12 := 1

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 5, 10] [([1],5), ([1, 5],0), ([0, 1, 5],4), ([0, 1, 4, 5],10), ([0, 1, 4, 5, 10],3), ([0, 1, 4, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],2), ([1],6), ([0, 2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 992, 960, 0, 0, 0, 0, 0, 0, 0, 536] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C101

namespace C102

def rows : Rows := [2040, 4024, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def mark : Fin 12 := 7

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 10] [([0],6), ([1],10), ([0, 6],2), ([0, 2, 6],10), ([0, 1, 2, 6, 10],1), ([0, 1, 2, 6, 10],3), ([0, 1, 2, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1976, 1984, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C102

namespace C103

def rows : Rows := [4024, 1992, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def mark : Fin 12 := 7

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 10] [([0],10), ([1],6), ([1, 6],2), ([1, 2, 6],10), ([0, 1, 2, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1976, 968, 2032, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C103

namespace C104

def rows : Rows := [4088, 1976, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def mark : Fin 12 := 7

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 10] [([0],10), ([2],10), ([0, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [2040, 952, 1984, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C104

namespace C105

def rows : Rows := [4088, 1944, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def mark : Fin 12 := 7

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 10] [([0],10), ([2],10), ([0, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [2040, 920, 2016, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C105

namespace C106

def rows : Rows := [4088, 2040, 1984, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 8, 10] [([1],8), ([2],0), ([1, 8],0), ([0, 1, 2, 8],4), ([0, 1, 2, 4, 8],10), ([0, 1, 2, 4, 8, 10],3), ([0, 1, 2, 4, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],3), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],3), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],3), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 992, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C106

namespace C107

def rows : Rows := [2040, 4088, 4032, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 10] [([0],5), ([2],10), ([0, 5],1), ([0, 1, 5],10), ([0, 1, 2, 5, 10],1), ([0, 1, 2, 5, 10],3), ([0, 1, 2, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2040, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C107

namespace C108

def rows : Rows := [4088, 1992, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry17.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![10, 8, 9, 7, 5, 6, 2, 3, 4, 0, 1] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover17 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C108

namespace C109

def rows : Rows := [4088, 2040, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 7, 10] [([1],7), ([2],0), ([1, 7],0), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],3), ([0, 1, 2, 4, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],3), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],3), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 992, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C109

def caseGroup10 : List OneMiddleExclusion := [C100.entry, C101.entry, C102.entry, C103.entry, C104.entry, C105.entry, C106.entry, C107.entry, C108.entry, C109.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
