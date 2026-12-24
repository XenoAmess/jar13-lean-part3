module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases17
public import FiniteTopologyModernSevenSingleMiddleCases18

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case176

def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C176.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C176.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [984, 2024, 2032, 960, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case176

namespace Case177

def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C177.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C177.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 984, 2016, 960, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case177

namespace Case178

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C178.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C178.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case178

namespace Case179

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C179.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C179.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 1016, 1008, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case179

namespace Case180

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C180.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C180.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 1000, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [1016, 496, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case180

namespace Case181

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C181.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C181.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 316] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case181

namespace Case182

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C182.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C182.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 2016, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case182

namespace Case183

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C183.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C183.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry25.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 9, 8, 7, 6, 3, 4, 5, 0, 1, 2] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover25 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C183.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case183

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
