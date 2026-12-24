module

public import FiniteTopologyWeakIncidenceLocalOrbitBank
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0064
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0065
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0066
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0067
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0068
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0069
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0070
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0071

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109

def bankGroup008 : List Rows := [FiniteTopology.Order13LowRanksCell0109.LocalOrbit0064.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0065.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0066.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0067.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0068.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0069.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0070.bottom, FiniteTopology.Order13LowRanksCell0109.LocalOrbit0071.bottom]

theorem bankGroup008_covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates Order13LowRanksCell0109.middle bankGroup008 := by
  intro bottom member
  simp only [bankGroup008, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0064.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0065.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0066.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0067.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0068.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0069.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0070.covered
  · exact FiniteTopology.Order13LowRanksCell0109.LocalOrbit0071.covered

#print axioms bankGroup008_covered

end Order13LowRanksCell0109

end FiniteTopology
