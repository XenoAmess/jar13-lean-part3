module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route003
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route004
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route005
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route006
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route007
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route008
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route009
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route010
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route011
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route012
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0076Route013

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0076

open Order13LowRanksCell0109

theorem exactPinned :
    pinnedWeightIncidenceRoster middle bottom options record.weights record.buckets record.residual 4 4 =
      routes.map IncidenceTopRoute.tops := by
  decide +kernel

theorem routed : routes.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  simp only [routes, List.all_append, routePart000_checked, routePart001_checked, routePart002_checked, routePart003_checked, routePart004_checked, routePart005_checked, routePart006_checked, routePart007_checked, routePart008_checked, routePart009_checked, routePart010_checked, routePart011_checked, routePart012_checked, routePart013_checked, Bool.true_and]

theorem covered : CoveredWeakWeightedLowerOrbit 13 4 4 Order13.certificates middle bottom := by
  have matching : weightedIncidenceTopRoster middle bottom 4 4 =
      pinnedWeightIncidenceRoster middle bottom options record.weights record.buckets record.residual 4 4 := by
    simpa only [record, bottom] using weightOrbitInputs_exact 4 4 optionsExact eulerExact inputsChecked
  have exactRoutes : weightedIncidenceTopRoster middle bottom 4 4 = routes.map IncidenceTopRoute.tops :=
    matching.trans exactPinned
  apply weakWeightedOrbit_of_check (entry := (bottom, routes)) (targets := targets)
  · exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr exactRoutes, routed⟩
  · exact weakIncidenceBank_from_checked witnessesChecked

#print axioms exactPinned
#print axioms covered

end Order13LowRanksCell0109.LocalOrbit0076

end FiniteTopology
