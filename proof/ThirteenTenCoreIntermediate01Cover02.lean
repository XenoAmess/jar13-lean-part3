module

public import ThirteenTenCoreIntermediate01

@[expose] public section

namespace ThirteenTenCore.Intermediate.S01

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered02 : coversInBlock 192 96 = true := by decide +kernel

#print axioms covered02

end ThirteenTenCore.Intermediate.S01
