module

public import FiniteTopologyTwelveSixFourNoBeat336Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

theorem pendingBlockChecked021 : (pendingBlock021.map Prod.fst).all (pendingCheck targets) = true :=
  pendingChecks_of_addresses (plans := pendingBlock021) (targets := targets) (by decide +kernel)

#print axioms pendingBlockChecked021

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
