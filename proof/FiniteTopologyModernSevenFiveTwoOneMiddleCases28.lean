module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases22

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case224

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C224.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C224.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry32.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![9, 10, 8, 7, 4, 5, 6, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover32 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C224.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case224

namespace Case225

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C225.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C225.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry32.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![9, 10, 8, 7, 4, 5, 6, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover32 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C225.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case225

namespace Case226

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C226.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C226.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry36.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![9, 10, 8, 7, 5, 6, 0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover36 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C226.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case226

namespace Case227

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C227.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C227.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry36.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![9, 10, 8, 7, 5, 6, 0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover36 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C227.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case227

namespace Case228

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C228.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C228.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 2016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry40.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![9, 10, 8, 7, 6, 0, 1, 2, 3, 4, 5] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover40 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C228.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case228

namespace Case229

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C229.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C229.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 2040, 2032, 2016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry40.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![9, 10, 8, 7, 6, 0, 1, 2, 3, 4, 5] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover40 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C229.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case229

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
