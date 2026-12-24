module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases18
public import FiniteTopologyModernSevenSingleMiddleCases19

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case184

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C184.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C184.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 284] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case184

namespace Case185

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C185.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C185.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 2016, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case185

namespace Case186

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C186.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C186.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry34.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 6, 4, 5, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover34 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C186.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case186

namespace Case187

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C187.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C187.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 992, 0, 0, 0, 0, 0, 0, 0, 536] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 268] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case187

namespace Case188

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C188.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C188.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 2016, 960, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case188

namespace Case189

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C189.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C189.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry37.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 6, 5, 0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover37 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C189.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case189

namespace Case190

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C190.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C190.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 1008, 0, 0, 0, 0, 0, 0, 0, 520] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 260] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case190

namespace Case191

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[32, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 992, 0, 992, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C191.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C191.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 2016, 992, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case191

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
