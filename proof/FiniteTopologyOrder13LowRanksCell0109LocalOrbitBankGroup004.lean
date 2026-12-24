module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0032
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0033
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0034
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0035
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0036
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0037
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0038
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109

def bankGroup004 : List Rows := [FiniteTopology.Order13LowRanksCell0109.LocalOrbit0032.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0033.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0034.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0035.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0036.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0037.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0038.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0039.bottom]

theorem bankGroup004_covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates Order13LowRanksCell0109.middle bankGroup004 := by
  intro bottom member
  simp only [bankGroup004, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0032.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0033.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0034.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0035.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0036.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0037.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0038.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0039.covered

#print axioms bankGroup004_covered

end Order13LowRanksCell0109

end FiniteTopology
