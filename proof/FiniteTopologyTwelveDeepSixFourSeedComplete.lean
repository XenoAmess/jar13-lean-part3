module

public import FiniteTopologyTwelveDeepSixFourSeedGeometry
public import FiniteTopologyTwelveDeepSixFourSeedLayout307
public import FiniteTopologyTwelveDeepSixFourSeedLayout316
public import FiniteTopologyTwelveDeepSixFourSeedLayout406

@[expose] public section
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed

/-- Degree-sorted representatives for every connected beat-free ten-point source
having the ordinary-six depth-two profile. Distinct rows may be isomorphic. -/
theorem ten_core_listed {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 10) (free : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 6 2) : InSeedRoster P :=
  restrict_shape size free connected profile cover307 cover316 cover406

#print axioms ten_core_listed
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
