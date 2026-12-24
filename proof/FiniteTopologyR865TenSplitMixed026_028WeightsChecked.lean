module

public import FiniteTopologyR865TenSplitMixed026_028BlockerData

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed026_028
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem fixed_edge_weights_checked :
    checkEdgeWeightBank 10 rows fixedEdgeWeights = true := by decide +kernel

#print axioms fixed_edge_weights_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed026_028
