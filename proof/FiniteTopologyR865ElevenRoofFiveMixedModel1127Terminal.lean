module

public import FiniteTopologyR865ElevenRoofFiveMixedModel1127BlockersAll
public import FiniteTopologyR865ElevenRoofFiveMixedModel1127MaskWindow017

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1127

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 11 rows) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder actual) := by
  have identified : actual = originalOrder := Subsingleton.elim _ _
  subst actual
  apply R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert
    (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · have same :
        maskClauses cert.facets.length fixedMasks =
          cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) := by
      rw [← support_exact]
      simp only [maskClauses, Array.map_map, Function.comp_def] <;> rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1127
