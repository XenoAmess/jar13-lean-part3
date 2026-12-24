module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C220

def rows : Rows := [4088, 2040, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 10 [508, 508, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  exact reject_deep_survivor ord target (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract target dense
      ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C220

namespace C221

def rows : Rows := [2040, 4088, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2040, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 10 [504, 1016, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_deep_survivor ord target (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract target dense
      ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 8, 3, 4, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C221

namespace C222

def rows : Rows := [4088, 2040, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 10 [508, 508, 0, 0, 0, 0, 0, 0, 0, 316] := orderCheck_sound (by decide +kernel)
  exact reject_deep_survivor ord target (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract target dense
      ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C222

namespace C223

def rows : Rows := [2040, 4088, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2040, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 9 [248, 504, 504, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_deep_survivor ord target (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract target dense
      ![0, 1, 2, 4, 5, 6, 7, 8, 10] ![0, 1, 2, 7, 3, 4, 5, 6, 7, 7, 8] (by decide +kernel) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C223

namespace C224

def rows : Rows := [4088, 2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1136]
def mark : Fin 12 := 0

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry32.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![9, 10, 8, 7, 4, 5, 6, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover32 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C224

namespace C225

def rows : Rows := [2040, 4088, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def mark : Fin 12 := 7

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry32.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![9, 10, 8, 7, 4, 5, 6, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover32 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C225

namespace C226

def rows : Rows := [4088, 2040, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1072]
def mark : Fin 12 := 0

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry36.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![9, 10, 8, 7, 5, 6, 0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover36 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C226

namespace C227

def rows : Rows := [2040, 4088, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def mark : Fin 12 := 6

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry36.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![9, 10, 8, 7, 5, 6, 0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover36 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C227

namespace C228

def rows : Rows := [4088, 2040, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1040]
def mark : Fin 12 := 0

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 2016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry40.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![9, 10, 8, 7, 6, 0, 1, 2, 3, 4, 5] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover40 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C228

namespace C229

def rows : Rows := [2040, 4088, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 32]
def mark : Fin 12 := 5

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 2016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry40.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![9, 10, 8, 7, 6, 0, 1, 2, 3, 4, 5] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover40 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C229

def caseGroup22 : List OneMiddleExclusion := [C220.entry, C221.entry, C222.entry, C223.entry, C224.entry, C225.entry, C226.entry, C227.entry, C228.entry, C229.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
