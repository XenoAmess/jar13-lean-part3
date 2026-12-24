module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0007Route000
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0007Route001
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0007Route002
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0007Route003
public import FiniteTopologyWeakIncidenceUnfilteredWeightBank

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0007

open Order13LowRanksCell0046

def routes : List IncidenceTopRoute := routePart000 ++ routePart001 ++ routePart002 ++ routePart003

theorem exactPinned :
    unfilteredPinnedWeightRoster middle options record 4 =
      routes.map IncidenceTopRoute.tops := by
  decide +kernel

theorem routed : routes.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  simp only [routes, List.all_append, routePart000_checked, routePart001_checked, routePart002_checked, routePart003_checked, Bool.true_and]

theorem covered : CoveredWeakWeightedLowerOrbit 13 5 4 Order13.certificates middle bottom := by
  exact weakWeightedOrbit_of_unfilteredPinnedRoutes (n := 13) (c := 5) (a := 4) (record := record)
    optionsExact eulerExact inputsChecked exactPinned routed (weakIncidenceBank_from_checked witnessesChecked)

#print axioms exactPinned
#print axioms covered

end Order13LowRanksCell0046.LocalOrbit0007

end FiniteTopology
