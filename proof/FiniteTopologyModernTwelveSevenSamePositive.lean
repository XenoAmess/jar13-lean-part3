module

public import FiniteTopologyModernTwelveSevenSamePositive0
public import FiniteTopologyModernTwelveSevenSamePositive1
public import FiniteTopologyModernTwelveSevenSamePositive2

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open TwelveDeepSevenRows

def sourceSlot : Fin 3 → Fin 29 := ![26, 27, 28]

/-- The three designated rows carry the full actual twelve-point (7,2) to (7,1) profile. -/
theorem row_has_profile (slot : Fin 3) :
    HasAtlasProfile (ofRows (TwelveDeepSevenRows.order (sourceSlot slot)) (Fin.last 11)) 7 2 7 1 := by
  fin_cases slot
  · exact Example0.actual
  · exact Example1.actual
  · exact Example2.actual

def Represents (M : MarkedOrder.{0}) (slot : Fin 3) : Prop :=
  ∃ labels : CategoryOrder (TwelveDeepSevenRows.order (sourceSlot slot)) ≃o M.Point,
    labels (Fin.last 11) = M.mark

/-- Any finite actual marked order represented by one of the checked rows has the claimed profile. -/
theorem actual_of_represented (M : MarkedOrder.{0}) [Finite M.Point] {slot : Fin 3}
    (represented : Represents M slot) : HasAtlasProfile M 7 2 7 1 := by
  obtain ⟨labels, pinned⟩ := represented
  exact (row_has_profile slot).of_orderIso labels pinned

/-- Two checked rows can represent the same marked order only if their row indices agree. -/
theorem unique_representative (M : MarkedOrder.{0}) {first second : Fin 3}
    (left : Represents M first) (right : Represents M second) : first = second := by
  obtain ⟨toM, firstPin⟩ := left
  obtain ⟨otherToM, secondPin⟩ := right
  let markedFirst : CategoryOrder (TwelveDeepSevenRows.order (sourceSlot first)) := Fin.last 11
  let markedSecond : CategoryOrder (TwelveDeepSevenRows.order (sourceSlot second)) := Fin.last 11
  have matched : toM markedFirst = otherToM markedSecond := firstPin.trans secondPin.symm
  have matchMark : (toM.trans otherToM.symm) (Fin.last 11) = Fin.last 11 :=
    (congrArg otherToM.symm matched).trans (otherToM.symm_apply_apply markedSecond)
  have injective : Function.Injective sourceSlot := by decide +kernel
  exact injective (distinct (sourceSlot first) (sourceSlot second) (toM.trans otherToM.symm) matchMark)

#print axioms row_has_profile
#print axioms actual_of_represented
#print axioms unique_representative

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame