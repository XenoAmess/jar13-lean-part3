module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0077Route000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0077Route001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0077Route002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0077Route003
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0077Route004
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0077Route005
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0077Route006
public import FiniteTopologyWeakIncidenceUnfilteredWeightBank

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0077

open Order13LowRanksCell0109

def routes : List IncidenceTopRoute := routePart000 ++ routePart001 ++ routePart002 ++ routePart003 ++ routePart004 ++ routePart005 ++ routePart006

theorem exactPinned :
    unfilteredPinnedWeightRoster middle options record 4 =
      routes.map IncidenceTopRoute.tops := by
  decide +kernel

theorem routed : routes.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  simp only [routes, List.all_append, routePart000_checked, routePart001_checked, routePart002_checked, routePart003_checked, routePart004_checked, routePart005_checked, routePart006_checked, Bool.true_and]

theorem covered : CoveredWeakWeightedLowerOrbit 13 4 4 Order13.certificates middle bottom := by
  exact weakWeightedOrbit_of_unfilteredPinnedRoutes (n := 13) (c := 4) (a := 4) (record := record)
    optionsExact eulerExact inputsChecked exactPinned routed (weakIncidenceBank_from_checked witnessesChecked)

#print axioms exactPinned
#print axioms covered

end Order13LowRanksCell0109.LocalOrbit0077

end FiniteTopology
