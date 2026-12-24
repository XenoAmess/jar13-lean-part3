module

public import FiniteTopologyR865EndpointOfMarkedProfile
public import FiniteTopologyModernDepthRiseFourActualComplete
public import FiniteTopologyModernDepthRiseFiveActualComplete

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum

theorem realized_4_1_to_4_2 : ConnectedWeakTwoNonDiagonalProfileAt 13 4 1 4 2 :=
  endpoint_of_marked_profile (FiniteTopology.ModernDepthRise.FourActual.sourceCard) (FiniteTopology.ModernDepthRise.realizes)

theorem realized_5_1_to_5_2 : ConnectedWeakTwoNonDiagonalProfileAt 13 5 1 5 2 :=
  endpoint_of_marked_profile (FiniteTopology.ModernDepthRise.FiveActual.sourceCard) (FiniteTopology.ModernDepthRise.FiveActual.realizes)

#print axioms realized_4_1_to_4_2
#print axioms realized_5_1_to_5_2

end FiniteTopology.MarkedOrder.R865EndpointSpectrum
