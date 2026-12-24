module

public import FiniteTopologySharpRise426ArchivedRoster
public import FiniteTopologySharpRise426Verified00
public import FiniteTopologySharpRise426Verified01
public import FiniteTopologySharpRise426Verified02
public import FiniteTopologySharpRise426Verified03
public import FiniteTopologySharpRise426Verified04
public import FiniteTopologySharpRise426Verified05
public import FiniteTopologySharpRise426Verified06
public import FiniteTopologySharpRise426Verified07
public import FiniteTopologySharpRise426Verified08
public import FiniteTopologySharpRise426Verified09
public import FiniteTopologySharpRise426Verified10

@[expose] public section

namespace FiniteTopology.HighTarget.Shape426

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem archivedRows_have_checked_disposition {r : Rows} (inside : r ∈ archivedRows) :
    HasCheckedRow r := by
  have inList := Array.mem_toList_iff.mpr inside
  simp only [archivedRows, Array.toList_append, List.mem_append, or_assoc] at inList
  rcases inList with within00 | within01 | within02 | within03 | within04 | within05 | within06 | within07 | within08 | within09 | within10
  · exact roster00_covers (Array.mem_toList_iff.mp within00)
  · exact roster01_covers (Array.mem_toList_iff.mp within01)
  · exact roster02_covers (Array.mem_toList_iff.mp within02)
  · exact roster03_covers (Array.mem_toList_iff.mp within03)
  · exact roster04_covers (Array.mem_toList_iff.mp within04)
  · exact roster05_covers (Array.mem_toList_iff.mp within05)
  · exact roster06_covers (Array.mem_toList_iff.mp within06)
  · exact roster07_covers (Array.mem_toList_iff.mp within07)
  · exact roster08_covers (Array.mem_toList_iff.mp within08)
  · exact roster09_covers (Array.mem_toList_iff.mp within09)
  · exact roster10_covers (Array.mem_toList_iff.mp within10)

#print axioms archivedRows_have_checked_disposition

end FiniteTopology.HighTarget.Shape426
