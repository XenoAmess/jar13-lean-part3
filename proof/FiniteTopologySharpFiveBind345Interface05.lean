module

public import FiniteTopologySharpFiveBind345Append
public import FiniteTopologySharpRise345Rows0020
public import FiniteTopologySharpRise345Rows0021
public import FiniteTopologySharpRise345Rows0022
public import FiniteTopologySharpRise345Rows0023
import FiniteTopologySharpFiveBind345G20
import FiniteTopologySharpFiveBind345G21
import FiniteTopologySharpFiveBind345G22
import FiniteTopologySharpFiveBind345G23

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem certifiedGroup20 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0020) : CertifiedRow r :=
  Group20.certified present

#print axioms certifiedGroup20

theorem certifiedGroup21 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0021) : CertifiedRow r :=
  Group21.certified present

#print axioms certifiedGroup21

theorem certifiedGroup22 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0022) : CertifiedRow r :=
  Group22.certified present

#print axioms certifiedGroup22

theorem certifiedGroup23 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0023) : CertifiedRow r :=
  Group23.certified present

#print axioms certifiedGroup23

end FiniteTopology.SharpFiveResidual.Bind345
