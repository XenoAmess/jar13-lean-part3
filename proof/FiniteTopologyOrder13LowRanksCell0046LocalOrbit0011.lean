module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0011Route000
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0011Route001
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0011Route002
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0011Route003
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0011Route004

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0011

open Order13LowRanksCell0046

def routes : List IncidenceTopRoute := routePart000 ++ routePart001 ++ routePart002 ++ routePart003 ++ routePart004

theorem exactPinned :
    pinnedWeightIncidenceRoster middle bottom options record.weights record.buckets record.residual 5 4 =
      routes.map IncidenceTopRoute.tops := by
  decide +kernel

theorem routed : routes.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  simp only [routes, List.all_append, routePart000_checked, routePart001_checked, routePart002_checked, routePart003_checked, routePart004_checked, Bool.true_and]

theorem covered : CoveredWeakWeightedLowerOrbit 13 5 4 Order13.certificates middle bottom := by
  have matching : weightedIncidenceTopRoster middle bottom 5 4 =
      pinnedWeightIncidenceRoster middle bottom options record.weights record.buckets record.residual 5 4 := by
    simpa only [record, bottom] using weightOrbitInputs_exact 5 4 optionsExact eulerExact inputsChecked
  have exactRoutes : weightedIncidenceTopRoster middle bottom 5 4 = routes.map IncidenceTopRoute.tops :=
    matching.trans exactPinned
  apply weakWeightedOrbit_of_check (entry := (bottom, routes)) (targets := targets)
  · exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr exactRoutes, routed⟩
  · exact weakIncidenceBank_from_checked witnessesChecked

#print axioms exactPinned
#print axioms covered

end Order13LowRanksCell0046.LocalOrbit0011

end FiniteTopology
