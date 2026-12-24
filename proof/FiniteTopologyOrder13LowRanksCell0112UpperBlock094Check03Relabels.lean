module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock094Check03Routes00
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock094Check03Routes01
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock094Check03Routes02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock094

open Order13LowRanksCell0112

def routePatchJoined :
    List IncidenceTopRoute := routePatchPart000 ++ routePatchPart001 ++ routePatchPart002 ++ routePatchPart003 ++ routePatchPart004 ++ routePatchPart005 ++ routePatchPart006 ++ routePatchPart007

theorem routePatchRoutes : routePatchRecord.routes = routePatchJoined := by
  rfl

theorem routePatchChecked : routePatchRecord.routes.all (checkIncidenceTopRoute 13 blockMiddle routePatchRecord.bottoms targets) = true := by
  rw [routePatchRoutes]
  simp only [routePatchJoined, List.all_append, routePatchPart000_checked, routePatchPart001_checked, routePatchPart002_checked, routePatchPart003_checked, routePatchPart004_checked, routePatchPart005_checked, routePatchPart006_checked, routePatchPart007_checked, Bool.true_and]

#print axioms routePatchRoutes
#print axioms routePatchChecked

end Order13LowRanksCell0112.UpperBlock094

end FiniteTopology
