module

public import FiniteTopologySharpFiveBind345Append
public import FiniteTopologySharpRise345Rows0028
import FiniteTopologySharpFiveBind345G28

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem certifiedGroup28 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0028) : CertifiedRow r :=
  Group28.certified present

#print axioms certifiedGroup28

end FiniteTopology.SharpFiveResidual.Bind345
