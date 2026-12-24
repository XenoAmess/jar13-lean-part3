module

public import FiniteTopologyR865EndpointOfMarkedProfile
public import FiniteTopologyModernThirteenDeepSevenSameFourFromSevenHistoricalDepth1
public import FiniteTopologyModernThirteenDeepSevenSameFourFromSevenHistoricalDepth2

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum

theorem realized_7_2_to_4_1 : ConnectedWeakTwoNonDiagonalProfileAt 13 7 2 4 1 :=
  endpoint_of_marked_profile (Nat.card_fin 13) (TwelveDeepSevenFour.ArchivalPositives.FourFromSevenHistoricalDepth1.realized)

theorem realized_7_2_to_4_2 : ConnectedWeakTwoNonDiagonalProfileAt 13 7 2 4 2 :=
  endpoint_of_marked_profile (Nat.card_fin 13) (TwelveDeepSevenFour.ArchivalPositives.FourFromSevenHistoricalDepth2.realized)

#print axioms realized_7_2_to_4_1
#print axioms realized_7_2_to_4_2

end FiniteTopology.MarkedOrder.R865EndpointSpectrum
