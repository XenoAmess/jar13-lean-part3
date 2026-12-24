module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check10Routes00
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check10Routes01
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check10Routes02
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check10Routes03
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check10Routes04

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock010

open Order13LowRanksCell0112

def routePatchJoined :
    List IncidenceTopRoute := routePatchPart000 ++ routePatchPart001 ++ routePatchPart002 ++ routePatchPart003 ++ routePatchPart004 ++ routePatchPart005 ++ routePatchPart006 ++ routePatchPart007 ++ routePatchPart008 ++ routePatchPart009 ++ routePatchPart010 ++ routePatchPart011 ++ routePatchPart012 ++ routePatchPart013

theorem routePatchRoutes : routePatchRecord.routes = routePatchJoined := by
  rfl

theorem routePatchChecked : routePatchRecord.routes.all (checkIncidenceTopRoute 13 blockMiddle routePatchRecord.bottoms targets) = true := by
  rw [routePatchRoutes]
  simp only [routePatchJoined, List.all_append, routePatchPart000_checked, routePatchPart001_checked, routePatchPart002_checked, routePatchPart003_checked, routePatchPart004_checked, routePatchPart005_checked, routePatchPart006_checked, routePatchPart007_checked, routePatchPart008_checked, routePatchPart009_checked, routePatchPart010_checked, routePatchPart011_checked, routePatchPart012_checked, routePatchPart013_checked, Bool.true_and]

#print axioms routePatchRoutes
#print axioms routePatchChecked

end Order13LowRanksCell0112.UpperBlock010

end FiniteTopology
