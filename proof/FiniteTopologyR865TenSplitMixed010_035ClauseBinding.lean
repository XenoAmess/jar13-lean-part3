module

public import FiniteTopologyR865TenSplitMixed010_035BlockerData
public import FiniteTopologyR865TenSplitMixed010_035TreeData

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed010_035
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem exact_clause_binding :
    cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) =
      (show Array (List (Fin cert.facets.length)) from fixedClauses) := by
  decide +kernel

#print axioms exact_clause_binding
end FiniteTopology.R865TenTargetReplay.SplitMixed010_035
