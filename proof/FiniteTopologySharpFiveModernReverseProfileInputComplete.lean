module

public import FiniteTopologySharpFiveModernReverseProfileInput00
public import FiniteTopologySharpFiveModernReverseProfileInput01
public import FiniteTopologySharpFiveModernReverseProfileInput02
public import FiniteTopologySharpFiveModernReverseProfileInput03
public import FiniteTopologySharpFiveModernReverseProfileInput04
public import FiniteTopologySharpFiveModernReverseProfileInput05
public import FiniteTopologySharpFiveModernReverseProfileInput06
public import FiniteTopologySharpFiveModernReverseProfileInput07
public import FiniteTopologySharpFiveModernReverseProfileInput08
public import FiniteTopologySharpFiveModernReverseProfileInput09
public import FiniteTopologySharpFiveModernReverseProfileInput10
public import FiniteTopologySharpFiveModernReverseProfileInput11
public import FiniteTopologySharpFiveModernReverseProfileInput12
public import FiniteTopologySharpFiveModernReverseProfileInput13
public import FiniteTopologySharpFiveModernReverseProfileInput14
public import FiniteTopologySharpFiveModernReverseProfileInput15
public import FiniteTopologySharpFiveModernReverseProfileInput16
public import FiniteTopologySharpFiveModernReverseProfileInput17
public import FiniteTopologySharpFiveModernReverseProfileInput18
public import FiniteTopologySharpFiveModernReverseProfileInput19
public import FiniteTopologySharpFiveModernReverseProfileInput20
public import FiniteTopologySharpFiveModernReverseProfileInput21
public import FiniteTopologySharpFiveModernReverseProfileInput22
public import FiniteTopologySharpFiveModernReverseProfileInput23
public import FiniteTopologySharpFiveModernReverseProfileInput24
public import FiniteTopologySharpFiveModernReverseProfileInput25
public import FiniteTopologySharpFiveModernReverseProfileInput26
public import FiniteTopologySharpFiveModernReverseProfileInput27
public import FiniteTopologySharpFiveModernReverseProfileInput28
public import FiniteTopologySharpFiveModernReverseProfileInput29
public import FiniteTopologySharpFiveModernReverseProfileInput30

@[expose] public section

namespace FiniteTopology.SharpFiveModern

open SharpRiseOrdinaryArchiveB5

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem typed_profile_inputs_in_archive {r : Rows} {d : DownUpDescriptor}
    (listed : (r,d) ∈ allMarkedRows) : ∃ e ∈ archive, (e.survivor, e.descriptor) = (r,d) := by
  simp only [allMarkedRows, List.mem_append, or_assoc] at listed
  rcases listed with h00 | h01 | h02 | h03 | h04 | h05 | h06 | h07 | h08 | h09 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30
  · exact auditTypedToFixed_sound ReverseInput00.checked (r,d) h00
  · exact auditTypedToFixed_sound ReverseInput01.checked (r,d) h01
  · exact auditTypedToFixed_sound ReverseInput02.checked (r,d) h02
  · exact auditTypedToFixed_sound ReverseInput03.checked (r,d) h03
  · exact auditTypedToFixed_sound ReverseInput04.checked (r,d) h04
  · exact auditTypedToFixed_sound ReverseInput05.checked (r,d) h05
  · exact auditTypedToFixed_sound ReverseInput06.checked (r,d) h06
  · exact auditTypedToFixed_sound ReverseInput07.checked (r,d) h07
  · exact auditTypedToFixed_sound ReverseInput08.checked (r,d) h08
  · exact auditTypedToFixed_sound ReverseInput09.checked (r,d) h09
  · exact auditTypedToFixed_sound ReverseInput10.checked (r,d) h10
  · exact auditTypedToFixed_sound ReverseInput11.checked (r,d) h11
  · exact auditTypedToFixed_sound ReverseInput12.checked (r,d) h12
  · exact auditTypedToFixed_sound ReverseInput13.checked (r,d) h13
  · exact auditTypedToFixed_sound ReverseInput14.checked (r,d) h14
  · exact auditTypedToFixed_sound ReverseInput15.checked (r,d) h15
  · exact auditTypedToFixed_sound ReverseInput16.checked (r,d) h16
  · exact auditTypedToFixed_sound ReverseInput17.checked (r,d) h17
  · exact auditTypedToFixed_sound ReverseInput18.checked (r,d) h18
  · exact auditTypedToFixed_sound ReverseInput19.checked (r,d) h19
  · exact auditTypedToFixed_sound ReverseInput20.checked (r,d) h20
  · exact auditTypedToFixed_sound ReverseInput21.checked (r,d) h21
  · exact auditTypedToFixed_sound ReverseInput22.checked (r,d) h22
  · exact auditTypedToFixed_sound ReverseInput23.checked (r,d) h23
  · exact auditTypedToFixed_sound ReverseInput24.checked (r,d) h24
  · exact auditTypedToFixed_sound ReverseInput25.checked (r,d) h25
  · exact auditTypedToFixed_sound ReverseInput26.checked (r,d) h26
  · exact auditTypedToFixed_sound ReverseInput27.checked (r,d) h27
  · exact auditTypedToFixed_sound ReverseInput28.checked (r,d) h28
  · exact auditTypedToFixed_sound ReverseInput29.checked (r,d) h29
  · exact auditTypedToFixed_sound ReverseInput30.checked (r,d) h30

#print axioms typed_profile_inputs_in_archive

end FiniteTopology.SharpFiveModern
