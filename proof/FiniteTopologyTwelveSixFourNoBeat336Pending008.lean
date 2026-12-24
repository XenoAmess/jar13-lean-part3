module

public import FiniteTopologyTwelveSixFourNoBeat336Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

theorem pendingBlockChecked008 : (pendingBlock008.map Prod.fst).all (pendingCheck targets) = true :=
  pendingChecks_of_addresses (plans := pendingBlock008) (targets := targets) (by decide +kernel)

#print axioms pendingBlockChecked008

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
