module

public import FiniteTopologyLSComputedEndpointSpectrum13OfCoresWithRetained

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum

/-- A checked marked profile of exact size supplies a point of the spectrum. -/
theorem endpoint_of_marked_profile {n a i b j : Nat} {M : MarkedOrder.{0}}
    (size : Nat.card M.Point = n) (profile : HasAtlasProfile M a i b j) :
    ConnectedWeakTwoNonDiagonalProfileAt n a i b j := by
  obtain ⟨changed, finite, connected, profiles⟩ := profile
  obtain ⟨enumeration, equality, weak, before, after⟩ := profiles
  exact ⟨changed, M.Point, M.order, enumeration, equality, M.mark,
    size, connected, weak, before, after⟩

#print axioms endpoint_of_marked_profile

end FiniteTopology.MarkedOrder.R865EndpointSpectrum
