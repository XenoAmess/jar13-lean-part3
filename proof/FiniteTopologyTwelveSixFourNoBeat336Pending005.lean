module

public import FiniteTopologyTwelveSixFourNoBeat336Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

theorem pendingBlockChecked005 : (pendingBlock005.map Prod.fst).all (pendingCheck targets) = true :=
  pendingChecks_of_addresses (plans := pendingBlock005) (targets := targets) (by decide +kernel)

#print axioms pendingBlockChecked005

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
