module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases19

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case192

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C192.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C192.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [892, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 640] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [444, 508, 0, 0, 0, 0, 0, 0, 0, 320] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case192

namespace Case193

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C193.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C193.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1800, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry15.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 3, 4, 5, 6, 2, 0, 1] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover15 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C193.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case193

namespace Case194

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C194.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C194.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [956, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 704] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [476, 508, 0, 0, 0, 0, 0, 0, 0, 352] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case194

namespace Case195

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C195.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C195.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [956, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 576] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [476, 508, 0, 0, 0, 0, 0, 0, 0, 288] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case195

namespace Case196

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C196.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C196.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1928, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry16.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 4, 5, 6, 2, 3, 0, 1] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover16 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C196.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case196

namespace Case197

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C197.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C197.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1928, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry26.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 4, 5, 6, 3, 0, 1, 2] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover26 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C197.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case197

namespace Case198

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C198.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C198.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [988, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 736] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [492, 508, 0, 0, 0, 0, 0, 0, 0, 368] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case198

namespace Case199

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C199.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C199.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [988, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 608] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [492, 508, 0, 0, 0, 0, 0, 0, 0, 304] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case199

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
