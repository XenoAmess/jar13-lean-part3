module

public import FiniteTopologyModernSevenHeightOneR6Actual
public import FiniteTopologyModernTwelveSevenSamePositive
public import FiniteTopologyModernSevenHeightOneTarget00
public import FiniteTopologyModernSevenHeightOneTarget01
public import FiniteTopologyModernSevenHeightOneTarget02
public import FiniteTopologyModernSevenHeightOneTarget03
public import FiniteTopologyModernSevenHeightOneTarget04
public import FiniteTopologyModernSevenHeightOneTarget05
public import FiniteTopologyModernSevenHeightOneTarget06
public import FiniteTopologyModernSevenHeightOneTarget07
public import FiniteTopologyModernSevenHeightOneTarget08
public import FiniteTopologyModernSevenHeightOneTarget09
public import FiniteTopologyModernSevenHeightOneTarget10
public import FiniteTopologyModernSevenHeightOneTarget13
public import FiniteTopologyModernSevenHeightOneTarget14
public import FiniteTopologyModernSevenHeightOneTarget17
public import FiniteTopologyModernSevenHeightOneTarget18
public import FiniteTopologyModernSevenHeightOneTarget19
public import FiniteTopologyModernSevenHeightOneTarget20
public import FiniteTopologyModernSevenHeightOneTarget21

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints

/-- The 21 public rows whose source admits the displayed two ordinary beat deletions. -/
def certifiedSlot : Fin 21 → Fin 29 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 26, 27, 28]

def certifiedTarget : Fin 21 → Nat × Nat := ![(5, 2), (5, 1), (5, 1), (5, 1), (5, 1), (6, 2), (6, 1), (6, 2), (6, 2), (6, 1), (6, 1), (6, 1), (6, 2), (6, 2), (6, 1), (6, 1), (6, 2), (6, 2), (7, 1), (7, 1), (7, 1)]

/-- The two endpoint coordinates hold for every listed representative. -/
theorem row_has_profile (i : Fin 21) :
    HasAtlasProfile (ofRows (TwelveDeepSevenRows.order (certifiedSlot i)) (Fin.last 11))
      7 2 (certifiedTarget i).1 (certifiedTarget i).2 := by
  fin_cases i
  · exact Target00.actual
  · exact Target01.actual
  · exact Target02.actual
  · exact Target03.actual
  · exact Target04.actual
  · exact Target05.actual
  · exact Target06.actual
  · exact Target07.actual
  · exact Target08.actual
  · exact Target09.actual
  · exact Target10.actual
  · exact Target13.actual
  · exact Target14.actual
  · exact Target17.actual
  · exact Target18.actual
  · exact Target19.actual
  · exact Target20.actual
  · exact Target21.actual
  · exact TwelveDeepSevenSame.Example0.actual
  · exact TwelveDeepSevenSame.Example1.actual
  · exact TwelveDeepSevenSame.Example2.actual

/-- The checked profile transfers to an arbitrary marked order isomorphic to a listed row. -/
theorem profile_of_representation (M : MarkedOrder.{0}) [Finite M.Point] (i : Fin 21)
    (labels : CategoryOrder (TwelveDeepSevenRows.order (certifiedSlot i)) ≃o M.Point)
    (mark : labels (Fin.last 11) = M.mark) :
    HasAtlasProfile M 7 2 (certifiedTarget i).1 (certifiedTarget i).2 :=
  (row_has_profile i).of_orderIso labels mark

/-- The listed rows represent distinct marked orders. -/
theorem certifiedSlot_injective : Function.Injective certifiedSlot := by
  decide +kernel

#print axioms row_has_profile
#print axioms profile_of_representation
#print axioms certifiedSlot_injective

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints
