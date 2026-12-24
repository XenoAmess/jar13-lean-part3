module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0080
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0081
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0082
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0083
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0084
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0085
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0086
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0087

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109

def bankGroup010 : List Rows := [FiniteTopology.Order13LowRanksCell0109.LocalOrbit0080.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0081.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0082.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0083.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0084.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0085.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0086.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0087.bottom]

theorem bankGroup010_covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates Order13LowRanksCell0109.middle bankGroup010 := by
  intro bottom member
  simp only [bankGroup010, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0080.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0081.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0082.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0083.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0084.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0085.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0086.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0087.covered

#print axioms bankGroup010_covered

end Order13LowRanksCell0109

end FiniteTopology
