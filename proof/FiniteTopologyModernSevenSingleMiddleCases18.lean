module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C180

def rows : Rows := [4088, 2024, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [2040, 1000, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 10 [1016, 496, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_deep_survivor ord target (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract target dense
      ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 8, 3, 4, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C180

namespace C181

def rows : Rows := [4088, 2040, 2016, 1792, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7, 10] [([1],7), ([2],0), ([1, 7],0), ([0, 1, 2, 7],3), ([0, 1, 2, 3, 7],10), ([0, 1, 2, 3, 7, 10],3), ([0, 1, 2, 3, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],3), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],3), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],3), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 1008, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C181

namespace C182

def rows : Rows := [2040, 4088, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 10] [([0],4), ([2],10), ([0, 4],1), ([0, 1, 4],10), ([0, 1, 2, 4, 10],1), ([0, 1, 2, 4, 10],3), ([0, 1, 2, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],5), ([1],5), ([2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2040, 2016, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C182

namespace C183

def rows : Rows := [4088, 2024, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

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

end C183

namespace C184

def rows : Rows := [4088, 2040, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 1136]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 6, 10] [([1],6), ([2],0), ([1, 6],0), ([0, 1, 2, 6],3), ([0, 1, 2, 3, 6],10), ([0, 1, 2, 3, 6, 10],3), ([0, 1, 2, 3, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],3), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],3), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 1008, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C184

namespace C185

def rows : Rows := [2040, 4088, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def mark : Fin 12 := 7

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 10] [([0],4), ([2],10), ([0, 4],1), ([0, 1, 4],10), ([0, 1, 2, 4, 10],1), ([0, 1, 2, 4, 10],3), ([0, 1, 2, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],5), ([1],5), ([2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2040, 2016, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C185

namespace C186

def rows : Rows := [4088, 2024, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def mark : Fin 12 := 7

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

end C186

namespace C187

def rows : Rows := [4088, 2040, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1072]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 5, 10] [([1],5), ([2],0), ([1, 5],0), ([0, 1, 2, 5],3), ([0, 1, 2, 3, 5],10), ([0, 1, 2, 3, 5, 10],3), ([0, 1, 2, 3, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],3), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],2), ([1],6), ([0, 2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 1008, 992, 0, 0, 0, 0, 0, 0, 0, 536] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C187

namespace C188

def rows : Rows := [2040, 4088, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def mark : Fin 12 := 6

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 4, 10] [([0],4), ([2],10), ([0, 4],1), ([0, 1, 4],10), ([0, 1, 2, 4, 10],1), ([0, 1, 2, 4, 10],3), ([0, 1, 2, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],5), ([1],5), ([2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 6] [([0],3), ([1],3), ([2],6), ([0, 1, 3],6), ([0, 1, 2, 3, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2040, 2016, 960, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C188

namespace C189

def rows : Rows := [4088, 2024, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def mark : Fin 12 := 6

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

end C189

def caseGroup18 : List OneMiddleExclusion := [C180.entry, C181.entry, C182.entry, C183.entry, C184.entry, C185.entry, C186.entry, C187.entry, C188.entry, C189.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
