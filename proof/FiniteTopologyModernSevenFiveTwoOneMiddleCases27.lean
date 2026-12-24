module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases21
public import FiniteTopologyModernSevenSingleMiddleCases22

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case216

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C216.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C216.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2024, 2032, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case216

namespace Case217

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C217.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C217.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1012, 1016, 992, 0, 0, 0, 0, 0, 0, 0, 536] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 508, 0, 0, 0, 0, 0, 0, 0, 268] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case217

namespace Case218

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C218.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C218.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry37.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 6, 5, 0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover37 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C218.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case218

namespace Case219

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C219.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C219.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2024, 2032, 960, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case219

namespace Case220

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C220.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C220.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 508, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 7] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case220

namespace Case221

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C221.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C221.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 1016, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case221

namespace Case222

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C222.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C222.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 508, 0, 0, 0, 0, 0, 0, 0, 316] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 7] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case222

namespace Case223

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C223.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C223.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case223

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
