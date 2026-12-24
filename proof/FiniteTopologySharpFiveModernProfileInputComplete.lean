module

public import FiniteTopologySharpFiveModernProfileInput00
public import FiniteTopologySharpFiveModernProfileInput01
public import FiniteTopologySharpFiveModernProfileInput02
public import FiniteTopologySharpFiveModernProfileInput03
public import FiniteTopologySharpFiveModernProfileInput04
public import FiniteTopologySharpFiveModernProfileInput05
public import FiniteTopologySharpFiveModernProfileInput06
public import FiniteTopologySharpFiveModernProfileInput07
public import FiniteTopologySharpFiveModernProfileInput08
public import FiniteTopologySharpFiveModernProfileInput09
public import FiniteTopologySharpFiveModernProfileInput10
public import FiniteTopologySharpFiveModernProfileInput11
public import FiniteTopologySharpFiveModernProfileInput12
public import FiniteTopologySharpFiveModernProfileInput13
public import FiniteTopologySharpFiveModernProfileInput14
public import FiniteTopologySharpFiveModernProfileInput15

public section

namespace FiniteTopology.SharpFiveModern

open SharpRiseOrdinaryArchiveB5

theorem archive_profile_inputs {entry : Entry} (listed : entry ∈ archive) :
    (entry.survivor, entry.descriptor) ∈ allMarkedRows ∧
      rowConnectivityCheck 13 entry.source = true := by
  simp only [archive, List.mem_append, or_assoc] at listed
  rcases listed with h00 | h01 | h02 | h03 | h04 | h05 | h06 | h07 | h08 | h09 | h10 | h11 | h12 | h13 | h14 | h15
  · exact auditEntries_sound ProfileInput00.checked entry h00
  · exact auditEntries_sound ProfileInput01.checked entry h01
  · exact auditEntries_sound ProfileInput02.checked entry h02
  · exact auditEntries_sound ProfileInput03.checked entry h03
  · exact auditEntries_sound ProfileInput04.checked entry h04
  · exact auditEntries_sound ProfileInput05.checked entry h05
  · exact auditEntries_sound ProfileInput06.checked entry h06
  · exact auditEntries_sound ProfileInput07.checked entry h07
  · exact auditEntries_sound ProfileInput08.checked entry h08
  · exact auditEntries_sound ProfileInput09.checked entry h09
  · exact auditEntries_sound ProfileInput10.checked entry h10
  · exact auditEntries_sound ProfileInput11.checked entry h11
  · exact auditEntries_sound ProfileInput12.checked entry h12
  · exact auditEntries_sound ProfileInput13.checked entry h13
  · exact auditEntries_sound ProfileInput14.checked entry h14
  · exact auditEntries_sound ProfileInput15.checked entry h15

#print axioms archive_profile_inputs

end FiniteTopology.SharpFiveModern
