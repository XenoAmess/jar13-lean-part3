module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C210

def rows : Rows := [2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 10] [([0],4), ([1],10), ([0, 4],2), ([0, 2, 4],10), ([0, 1, 2, 4, 10],1), ([0, 1, 2, 4, 10],3), ([0, 1, 2, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],5), ([1],5), ([2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2024, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C210

namespace C211

def rows : Rows := [4088, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7, 10] [([0],2), ([0, 2],7), ([0, 2, 7],1), ([0, 1, 2, 7],3), ([0, 1, 2, 3, 7],10), ([0, 1, 2, 3, 7, 10],4), ([0, 1, 2, 3, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],4), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],4), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],4), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],4), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1012, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C211

namespace C212

def rows : Rows := [2040, 4072, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 1248]
def mark : Fin 12 := 1

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry25.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![10, 9, 8, 7, 6, 3, 4, 5, 0, 1, 2] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover25 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C212

namespace C213

def rows : Rows := [2040, 4072, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 10] [([0],4), ([1],10), ([0, 4],2), ([0, 2, 4],10), ([0, 1, 2, 4, 10],1), ([0, 1, 2, 4, 10],3), ([0, 1, 2, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],5), ([1],5), ([2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2024, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C213

namespace C214

def rows : Rows := [4088, 2024, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1136]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 6, 10] [([0],2), ([0, 2],6), ([0, 2, 6],1), ([0, 1, 2, 6],3), ([0, 1, 2, 3, 6],10), ([0, 1, 2, 3, 6, 10],4), ([0, 1, 2, 3, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],4), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],4), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],4), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1012, 1016, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C214

namespace C215

def rows : Rows := [2040, 4072, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1120]
def mark : Fin 12 := 1

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry34.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![10, 8, 9, 7, 6, 4, 5, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover34 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C215

namespace C216

def rows : Rows := [2040, 4072, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def mark : Fin 12 := 7

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 10] [([0],4), ([1],10), ([0, 4],2), ([0, 2, 4],10), ([0, 1, 2, 4, 10],1), ([0, 1, 2, 4, 10],3), ([0, 1, 2, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],5), ([1],5), ([2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2024, 2032, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C216

namespace C217

def rows : Rows := [4088, 2024, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1072]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 5, 10] [([0],2), ([0, 2],5), ([0, 2, 5],1), ([0, 1, 2, 5],3), ([0, 1, 2, 3, 5],10), ([0, 1, 2, 3, 5, 10],4), ([0, 1, 2, 3, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],4), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],2), ([1],6), ([0, 2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],4), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1012, 1016, 992, 0, 0, 0, 0, 0, 0, 0, 536] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C217

namespace C218

def rows : Rows := [2040, 4072, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1056]
def mark : Fin 12 := 1

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry37.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![10, 8, 9, 7, 6, 5, 0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover37 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C218

namespace C219

def rows : Rows := [2040, 4072, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def mark : Fin 12 := 6

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 10] [([0],4), ([1],10), ([0, 4],2), ([0, 2, 4],10), ([0, 1, 2, 4, 10],1), ([0, 1, 2, 4, 10],3), ([0, 1, 2, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],5), ([1],5), ([2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 6] [([0],3), ([1],3), ([2],6), ([0, 1, 3],6), ([0, 1, 2, 3, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2024, 2032, 960, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C219

def caseGroup21 : List OneMiddleExclusion := [C210.entry, C211.entry, C212.entry, C213.entry, C214.entry, C215.entry, C216.entry, C217.entry, C218.entry, C219.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
