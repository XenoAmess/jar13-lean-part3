module

public import FiniteTopologyModernSevenDeepToFiveTwoTightCases0
public import FiniteTopologyModernSevenDeepToFiveTwoTightCases1
public import FiniteTopologyModernSevenDeepToFiveTwoTightCases2
public import FiniteTopologyModernSevenDeepToFiveTwoTightCases3
public import FiniteTopologyModernSevenDeepToFiveTwoTightCases4
public import FiniteTopologyModernSevenDeepToFiveTwoTightCases5
public import FiniteTopologyModernSevenDeepToFiveTwoTightCases6
public import FiniteTopologyModernSevenDeepToFiveTwoTightCases7

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open TwelveDeepSevenSame

theorem tightResult (i : Fin 32) (ord : StrictOrder 12 (tightBankRow i))
    (actual : HasAtlasProfile (ofRows ord (tightBankMark i)) 7 2 5 2) :
    Represents (ofRows ord (tightBankMark i)) := by
  fin_cases i
  · exact onC00 ord actual
  · exact onC01 ord actual
  · exact onC02 ord actual
  · exact onC03 ord actual
  · exact onC04 ord actual
  · exact onC05 ord actual
  · exact onC06 ord actual
  · exact onC07 ord actual
  · exact onC08 ord actual
  · exact onC09 ord actual
  · exact onC10 ord actual
  · exact onC11 ord actual
  · exact onC12 ord actual
  · exact onC13 ord actual
  · exact onC14 ord actual
  · exact onC15 ord actual
  · exact onC16 ord actual
  · exact onC17 ord actual
  · exact onC18 ord actual
  · exact onC19 ord actual
  · exact onC20 ord actual
  · exact onC21 ord actual
  · exact onC22 ord actual
  · exact onC23 ord actual
  · exact onC24 ord actual
  · exact onC25 ord actual
  · exact onC26 ord actual
  · exact onC27 ord actual
  · exact onC28 ord actual
  · exact onC29 ord actual
  · exact onC30 ord actual
  · exact onC31 ord actual

theorem same_checked_routes {r : Nat} {mark : Fin 10} {entries : List SplitRoute}
    (full : entries.map SplitRoute.masks = splitPairs r mark)
    (valid : entries.all (fun e => e.check r mark) = true)
    {masks : Nat × Nat} (mem : masks ∈ splitPairs r mark)
    (ord : StrictOrder 12 (splitOrderRows r mark masks))
    (actual : HasAtlasProfile (ofRows ord mark.castSucc.castSucc) 7 2 5 2) :
    Represents (ofRows ord mark.castSucc.castSucc) := by
  rw [← full] at mem
  obtain ⟨route,listed,eq⟩ := List.mem_map.mp mem
  subst masks
  have flags := List.all_eq_true.mp valid route listed
  simp only [SplitRoute.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_true_left] at flags
  obtain ⟨⟨fixed, injective⟩, comp⟩ := flags
  let model := orderCheck_sound (tightBankOrderCheck route.model)
  let label := checkedLabeling ord model route.labels injective comp
  have pinned : label mark.castSucc.castSucc = tightBankMark route.model := fixed
  letI : Finite ((ofRows model (tightBankMark route.model)).Point) :=
    inferInstanceAs (Finite (Fin 12))
  have carried : HasAtlasProfile (ofRows model (tightBankMark route.model)) 7 2 5 2 :=
    actual.of_orderIso label pinned
  obtain ⟨labels, correct⟩ := tightResult route.model model carried
  refine ⟨labels.trans label.symm,?_⟩
  exact (congrArg label.symm correct).trans (label.symm_apply_eq.mpr pinned.symm)

#print axioms tightResult
#print axioms same_checked_routes

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
