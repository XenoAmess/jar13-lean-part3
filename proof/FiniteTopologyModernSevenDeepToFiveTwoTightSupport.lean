module

public import FiniteTopologyModernSevenDeepToFiveTwoSingleton
public import FiniteTopologyModernSevenTightSplitBank

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame

theorem rejects_clique_survivor {r q : Rows} {mark : Fin 12}
    (ord : StrictOrder 12 r) (survivor : StrictOrder 11 q)
    (same : ∀ a b : Fin 11, strict q a b = strict r (mark.succAbove a) (mark.succAbove b))
    (noFive : ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder survivor)) 5)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 5 2) : False := by
  classical
  let removed := chosenLabelDeleteIso ord survivor mark same
  obtain ⟨_,finite,_,endpoints⟩ := actual
  letI : Finite ((ofRows ord mark).Point) := finite
  letI : Fintype ((ofRows ord mark).Point) := Fintype.ofFinite _
  letI : Fintype (CategoryOrder survivor) := inferInstanceAs (Fintype (Fin 11))
  letI : DecidableEq (CategoryOrder survivor) := inferInstanceAs (DecidableEq (Fin 11))
  exact noFive (endpoints.holds.2.2.of_orderIso removed).1.1

#print axioms rejects_clique_survivor

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
