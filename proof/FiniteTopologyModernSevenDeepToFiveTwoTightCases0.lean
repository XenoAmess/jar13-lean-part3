module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

theorem onC00 (ord : StrictOrder 12 TightSplitBank.C00.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C00.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C00.mark) := by
  let target : StrictOrder 11 [508, 124, 0, 0, 0, 0, 0, 0, 0, 12, 500] := orderCheck_sound (by decide +kernel)
  exact False.elim (rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_six_clique target ![2, 4, 5, 6, 7, 8] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) actual)

#print axioms onC00

theorem onC01 (ord : StrictOrder 12 TightSplitBank.C01.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C01.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C01.mark) := by
  let model := TwelveDeepSevenRows.order 3
  let labels := checkedLabeling ord model ![11, 1, 2, 10, 8, 9, 6, 7, 4, 5, 0, 3] (by decide +kernel) (by decide +kernel)
  have exactMark : labels TightSplitBank.C01.mark = (Fin.last 11 : Fin 12) := by rfl
  letI : Finite ((ofRows model (Fin.last 11)).Point) := inferInstanceAs (Finite (Fin 12))
  have copy : HasAtlasProfile (ofRows model (Fin.last 11)) 7 2 5 2 :=
    actual.of_orderIso labels exactMark
  exact False.elim (target_depth_one_denies_two _ Target03.actual copy)

#print axioms onC01

theorem onC02 (ord : StrictOrder 12 TightSplitBank.C02.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C02.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C02.mark) := by
  let model := TwelveDeepSevenRows.order 2
  let labels := checkedLabeling ord model ![11, 1, 2, 10, 6, 7, 8, 9, 4, 5, 3, 0] (by decide +kernel) (by decide +kernel)
  have exactMark : labels TightSplitBank.C02.mark = (Fin.last 11 : Fin 12) := by rfl
  letI : Finite ((ofRows model (Fin.last 11)).Point) := inferInstanceAs (Finite (Fin 12))
  have copy : HasAtlasProfile (ofRows model (Fin.last 11)) 7 2 5 2 :=
    actual.of_orderIso labels exactMark
  exact False.elim (target_depth_one_denies_two _ Target02.actual copy)

#print axioms onC02

theorem onC03 (ord : StrictOrder 12 TightSplitBank.C03.rows)
    (actual : HasAtlasProfile (ofRows ord TightSplitBank.C03.mark) 7 2 5 2) :
    Represents (ofRows ord TightSplitBank.C03.mark) := by
  let model := TwelveDeepSevenRows.order 0
  let labels := checkedLabeling ord model ![11, 1, 2, 10, 6, 7, 8, 9, 4, 5, 3, 0] (by decide +kernel) (by decide +kernel)
  have exactMark : labels TightSplitBank.C03.mark = (Fin.last 11 : Fin 12) := by rfl
  exact ⟨labels.symm,labels.symm_apply_eq.mpr exactMark.symm⟩

#print axioms onC03

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
