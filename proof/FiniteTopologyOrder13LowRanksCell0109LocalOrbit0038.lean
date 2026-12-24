module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack003
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack004
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack005
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack006
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack007
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack008
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack009
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack010
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack011
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack012
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack013
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack014
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack015
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack016
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack017
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack018
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack019
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack020
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack021
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack022
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack023
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack024
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038RoutePack025
public import FiniteTopologyWeakIncidenceUnfilteredWeightBank

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0038

open Order13LowRanksCell0109

def routes : List IncidenceTopRoute := routePart000 ++ routePart001 ++ routePart002 ++ routePart003 ++ routePart004 ++ routePart005 ++ routePart006 ++ routePart007 ++ routePart008 ++ routePart009 ++ routePart010 ++ routePart011 ++ routePart012 ++ routePart013 ++ routePart014 ++ routePart015 ++ routePart016 ++ routePart017 ++ routePart018 ++ routePart019 ++ routePart020 ++ routePart021 ++ routePart022 ++ routePart023 ++ routePart024 ++ routePart025 ++ routePart026 ++ routePart027 ++ routePart028 ++ routePart029 ++ routePart030 ++ routePart031 ++ routePart032 ++ routePart033 ++ routePart034 ++ routePart035 ++ routePart036 ++ routePart037 ++ routePart038 ++ routePart039 ++ routePart040 ++ routePart041 ++ routePart042 ++ routePart043 ++ routePart044 ++ routePart045 ++ routePart046 ++ routePart047 ++ routePart048 ++ routePart049 ++ routePart050 ++ routePart051 ++ routePart052 ++ routePart053 ++ routePart054 ++ routePart055 ++ routePart056 ++ routePart057 ++ routePart058 ++ routePart059 ++ routePart060 ++ routePart061 ++ routePart062 ++ routePart063 ++ routePart064 ++ routePart065 ++ routePart066 ++ routePart067 ++ routePart068 ++ routePart069 ++ routePart070 ++ routePart071 ++ routePart072 ++ routePart073 ++ routePart074 ++ routePart075 ++ routePart076

theorem exactPinned :
    unfilteredPinnedWeightRoster middle options record 4 =
      routes.map IncidenceTopRoute.tops := by
  decide +kernel

theorem routed : routes.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  simp only [routes, List.all_append, routePart000_checked, routePart001_checked, routePart002_checked, routePart003_checked, routePart004_checked, routePart005_checked, routePart006_checked, routePart007_checked, routePart008_checked, routePart009_checked, routePart010_checked, routePart011_checked, routePart012_checked, routePart013_checked, routePart014_checked, routePart015_checked, routePart016_checked, routePart017_checked, routePart018_checked, routePart019_checked, routePart020_checked, routePart021_checked, routePart022_checked, routePart023_checked, routePart024_checked, routePart025_checked, routePart026_checked, routePart027_checked, routePart028_checked, routePart029_checked, routePart030_checked, routePart031_checked, routePart032_checked, routePart033_checked, routePart034_checked, routePart035_checked, routePart036_checked, routePart037_checked, routePart038_checked, routePart039_checked, routePart040_checked, routePart041_checked, routePart042_checked, routePart043_checked, routePart044_checked, routePart045_checked, routePart046_checked, routePart047_checked, routePart048_checked, routePart049_checked, routePart050_checked, routePart051_checked, routePart052_checked, routePart053_checked, routePart054_checked, routePart055_checked, routePart056_checked, routePart057_checked, routePart058_checked, routePart059_checked, routePart060_checked, routePart061_checked, routePart062_checked, routePart063_checked, routePart064_checked, routePart065_checked, routePart066_checked, routePart067_checked, routePart068_checked, routePart069_checked, routePart070_checked, routePart071_checked, routePart072_checked, routePart073_checked, routePart074_checked, routePart075_checked, routePart076_checked, Bool.true_and]

theorem covered : CoveredWeakWeightedLowerOrbit 13 4 4 Order13.certificates middle bottom := by
  exact weakWeightedOrbit_of_unfilteredPinnedRoutes (n := 13) (c := 4) (a := 4) (record := record)
    optionsExact eulerExact inputsChecked exactPinned routed (by rw [targetsExact]; exact weakIncidenceBank_from_checked witnessesChecked)

#print axioms exactPinned
#print axioms covered

end Order13LowRanksCell0109.LocalOrbit0038

end FiniteTopology
