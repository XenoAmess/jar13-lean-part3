module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases20

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case200

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C200.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C200.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [988, 1016, 960, 0, 0, 0, 0, 0, 0, 0, 544] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [492, 508, 0, 0, 0, 0, 0, 0, 0, 272] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case200

namespace Case201

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C201.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C201.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry17.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 5, 6, 2, 3, 4, 0, 1] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover17 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C201.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case201

namespace Case202

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C202.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C202.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry27.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 5, 6, 3, 4, 0, 1, 2] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover27 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C202.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case202

namespace Case203

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C203.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C203.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry33.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 5, 6, 4, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover33 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C203.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case203

namespace Case204

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C204.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C204.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1012, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 744] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 508, 0, 0, 0, 0, 0, 0, 0, 372] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case204

namespace Case205

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C205.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C205.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1012, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 616] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 508, 0, 0, 0, 0, 0, 0, 0, 308] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case205

namespace Case206

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C206.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C206.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1012, 1016, 960, 0, 0, 0, 0, 0, 0, 0, 552] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 508, 0, 0, 0, 0, 0, 0, 0, 276] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case206

namespace Case207

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C207.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C207.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1012, 1016, 992, 0, 0, 0, 0, 0, 0, 0, 520] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 508, 0, 0, 0, 0, 0, 0, 0, 260] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case207

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
