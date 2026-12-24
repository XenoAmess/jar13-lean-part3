module

public import ThirteenTenCoreIntermediate00

@[expose] public section

namespace ThirteenTenCore.Intermediate.S00

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered08 : coversInBlock 768 45 = true := by decide +kernel

#print axioms covered08

end ThirteenTenCore.Intermediate.S00
