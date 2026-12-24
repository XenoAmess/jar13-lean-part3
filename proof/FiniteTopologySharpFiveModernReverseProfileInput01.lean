module

public import FiniteTopologySharpFiveModernReverseProfileInputs

@[expose] public section

namespace FiniteTopology.SharpFiveModern

open SharpRiseOrdinaryArchiveB5

set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace ReverseInput01

def indices : List Nat := [8, 9, 10, 11, 12, 13, 14, 15]
theorem checked : auditTypedToFixed Marked001.markedRows indices = true := by decide +kernel

#print axioms checked

end ReverseInput01
end FiniteTopology.SharpFiveModern
