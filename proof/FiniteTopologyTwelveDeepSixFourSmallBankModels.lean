module

public import FiniteTopologyTwelveDeepSixFourSmallBankModels00
public import FiniteTopologyTwelveDeepSixFourSmallBankModels01
public import FiniteTopologyTwelveDeepSixFourSmallBankModels02
public import FiniteTopologyTwelveDeepSixFourSmallBankModels03
public import FiniteTopologyTwelveDeepSixFourSmallBankModels04
public import FiniteTopologyTwelveDeepSixFourSmallBankModels05

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage

open Topology

def smallModelRows : List Rows := (smallWitness00Rows ++ smallWitness01Rows ++ smallWitness02Rows ++ smallWitness03Rows ++ smallWitness04Rows ++ smallWitness05Rows)

theorem small_model_bank : FixedSmallCoverBank 5 smallModelRows := appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (smallWitness00Cover) smallWitness01Cover) smallWitness02Cover) smallWitness03Cover) smallWitness04Cover) smallWitness05Cover

#print axioms small_model_bank

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage
