module

public import FiniteTopologyR490NoBeat426IndexOneGeometry

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

theorem archive426IndexOneChoices_eq :
    archive426IndexOneChoices =
      [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12),
       (13, 13), (14, 14), (15, 15), (23, 20), (27, 24), (31, 28), (39, 34),
       (45, 40), (47, 42), (55, 48), (63, 56)] := by
  decide +kernel

theorem archive426IndexOneState_eq : archive426IndexOneState = ⟨7, 1⟩ := by
  rfl

#print axioms archive426IndexOneChoices_eq
#print axioms archive426IndexOneState_eq

end FiniteTopology.R490FloorChecks
