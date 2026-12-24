module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C200

def rows : Rows := [1976, 4040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1088]
def mark : Fin 12 := 1

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3] [([0],3), ([1],3), ([0, 1, 3],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 6, 10] [([0],2), ([0, 2],6), ([0, 2, 6],1), ([0, 1, 2, 6],5), ([0, 1, 2, 5, 6],10), ([0, 1, 2, 5, 6, 10],9), ([0, 1, 2, 5, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],9), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [988, 1016, 960, 0, 0, 0, 0, 0, 0, 0, 544] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C200

namespace C201

def rows : Rows := [2040, 4040, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1472]
def mark : Fin 12 := 1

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

end C201

namespace C202

def rows : Rows := [2040, 4040, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 1216]
def mark : Fin 12 := 1

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry27.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![10, 8, 9, 7, 5, 6, 3, 4, 0, 1, 2] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover27 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C202

namespace C203

def rows : Rows := [2040, 4040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1088]
def mark : Fin 12 := 1

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry33.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![10, 8, 9, 7, 5, 6, 4, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover33 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C203

namespace C204

def rows : Rows := [4056, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1488]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 4, 10] [([0],4), ([0, 4],1), ([0, 1, 4],3), ([0, 1, 3, 4],10), ([0, 1, 3, 4, 10],5), ([0, 1, 3, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],5), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],5), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],5), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],5), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1012, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 744] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C204

namespace C205

def rows : Rows := [4056, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 1232]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 4, 10] [([0],4), ([0, 4],1), ([0, 1, 4],3), ([0, 1, 3, 4],10), ([0, 1, 3, 4, 10],5), ([0, 1, 3, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],5), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],5), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],5), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1012, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 616] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C205

namespace C206

def rows : Rows := [4056, 2024, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1104]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 4, 10] [([0],4), ([0, 4],1), ([0, 1, 4],3), ([0, 1, 3, 4],10), ([0, 1, 3, 4, 10],5), ([0, 1, 3, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],5), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],2), ([1],6), ([0, 2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],5), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1012, 1016, 960, 0, 0, 0, 0, 0, 0, 0, 552] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C206

namespace C207

def rows : Rows := [4056, 2024, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1040]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 4, 10] [([0],4), ([0, 4],1), ([0, 1, 4],3), ([0, 1, 3, 4],10), ([0, 1, 3, 4, 10],9), ([0, 1, 3, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5] [([0],2), ([1],5), ([0, 2],5), ([0, 1, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6] [([0],2), ([1],6), ([0, 2],6), ([0, 1, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],9), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1012, 1016, 992, 0, 0, 0, 0, 0, 0, 0, 520] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C207

namespace C208

def rows : Rows := [4088, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],3), ([0, 1, 2, 3, 8],10), ([0, 1, 2, 3, 8, 10],4), ([0, 1, 2, 3, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],4), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],4), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],4), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],4), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],4), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1012, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C208

namespace C209

def rows : Rows := [2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1504]
def mark : Fin 12 := 1

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 752] := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 10 [508, 508, 0, 0, 0, 0, 0, 0, 0, 376] := orderCheck_sound (by decide +kernel)
  exact reject_deep_survivor ord target (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract target dense
      ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C209

def caseGroup20 : List OneMiddleExclusion := [C200.entry, C201.entry, C202.entry, C203.entry, C204.entry, C205.entry, C206.entry, C207.entry, C208.entry, C209.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
