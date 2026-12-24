module

public import ThirteenTenCoreIntermediate08

@[expose] public section

namespace ThirteenTenCore.Intermediate.S08

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered01 : coversInBlock 96 96 = true := by decide +kernel

#print axioms covered01

end ThirteenTenCore.Intermediate.S08
