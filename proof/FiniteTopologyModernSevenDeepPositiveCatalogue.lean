module

public import FiniteTopologyModernSevenHeightOneCatalogue
public import FiniteTopologyModernSevenHigherTarget11
public import FiniteTopologyModernSevenHigherTarget12
public import FiniteTopologyModernSevenHigherTarget15
public import FiniteTopologyModernSevenHigherTarget16
public import FiniteTopologyModernSevenHigherTarget22
public import FiniteTopologyModernSevenHigherTarget23
public import FiniteTopologyModernSevenHigherTarget24
public import FiniteTopologyModernSevenHigherTarget25

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints

/-- Endpoint coordinates of the 29 recorded representatives in this source fibre. -/
def targetOf (i : Fin 29) : Nat × Nat := (![(5, 2), (5, 1), (5, 1), (5, 1), (5, 1), (6, 2), (6, 1), (6, 2), (6, 2), (6, 1), (6, 1), (6, 2), (6, 2), (6, 1), (6, 2), (6, 2), (6, 2), (6, 2), (6, 1), (6, 1), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (6, 2), (7, 1), (7, 1), (7, 1)] : Fin 29 → Nat × Nat) i

/-- Each recorded representative carries its full actual marked weak-deletion profile. -/
theorem all_rows_have_profile (i : Fin 29) :
    HasAtlasProfile (ofRows (TwelveDeepSevenRows.order i) (Fin.last 11))
      7 2 (targetOf i).1 (targetOf i).2 := by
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
  · exact Higher11.actual
  · exact Higher12.actual
  · exact Target13.actual
  · exact Target14.actual
  · exact Higher15.actual
  · exact Higher16.actual
  · exact Target17.actual
  · exact Target18.actual
  · exact Target19.actual
  · exact Target20.actual
  · exact Target21.actual
  · exact Higher22.actual
  · exact Higher23.actual
  · exact Higher24.actual
  · exact Higher25.actual
  · exact TwelveDeepSevenSame.Example0.actual
  · exact TwelveDeepSevenSame.Example1.actual
  · exact TwelveDeepSevenSame.Example2.actual

/-- The complete per-representative profile transports along any marked order isomorphism. -/
theorem actual_of_public_row (M : MarkedOrder.{0}) [Finite M.Point] (i : Fin 29)
    (labels : CategoryOrder (TwelveDeepSevenRows.order i) ≃o M.Point)
    (pin : labels (Fin.last 11) = M.mark) :
    HasAtlasProfile M 7 2 (targetOf i).1 (targetOf i).2 :=
  (all_rows_have_profile i).of_orderIso labels pin

#print axioms all_rows_have_profile
#print axioms actual_of_public_row

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints
