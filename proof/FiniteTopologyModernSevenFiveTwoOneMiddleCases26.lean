module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases20
public import FiniteTopologyModernSevenSingleMiddleCases21

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case208

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C208.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C208.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1012, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 508, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case208

namespace Case209

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C209.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C209.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 752] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 508, 0, 0, 0, 0, 0, 0, 0, 376] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 7] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case209

namespace Case210

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C210.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C210.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2024, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 1008, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case210

namespace Case211

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C211.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C211.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1012, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 508, 0, 0, 0, 0, 0, 0, 0, 316] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case211

namespace Case212

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C212.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C212.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry25.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 9, 8, 7, 6, 3, 4, 5, 0, 1, 2] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover25 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C212.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case212

namespace Case213

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C213.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C213.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2024, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case213

namespace Case214

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C214.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C214.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1012, 1016, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 508, 0, 0, 0, 0, 0, 0, 0, 284] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case214

namespace Case215

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C215.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C215.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2024, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry34.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 6, 4, 5, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover34 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C215.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case215

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
