module

public import ThirteenTenCoreIntermediate12

@[expose] public section

namespace ThirteenTenCore.Intermediate.S12

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered03 : coversInBlock 288 96 = true := by decide +kernel

#print axioms covered03

end ThirteenTenCore.Intermediate.S12
