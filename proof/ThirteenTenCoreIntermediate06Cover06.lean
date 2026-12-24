module

public import ThirteenTenCoreIntermediate06

@[expose] public section

namespace ThirteenTenCore.Intermediate.S06

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered06 : coversInBlock 576 60 = true := by decide +kernel

#print axioms covered06

end ThirteenTenCore.Intermediate.S06
