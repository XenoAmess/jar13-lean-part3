module

public import FiniteTopologySharpFiveBind345Append
public import FiniteTopologySharpRise345Rows0016
public import FiniteTopologySharpRise345Rows0017
public import FiniteTopologySharpRise345Rows0018
public import FiniteTopologySharpRise345Rows0019
import FiniteTopologySharpFiveBind345G16
import FiniteTopologySharpFiveBind345G17
import FiniteTopologySharpFiveBind345G18
import FiniteTopologySharpFiveBind345G19

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem certifiedGroup16 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0016) : CertifiedRow r :=
  Group16.certified present

#print axioms certifiedGroup16

theorem certifiedGroup17 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0017) : CertifiedRow r :=
  Group17.certified present

#print axioms certifiedGroup17

theorem certifiedGroup18 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0018) : CertifiedRow r :=
  Group18.certified present

#print axioms certifiedGroup18

theorem certifiedGroup19 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0019) : CertifiedRow r :=
  Group19.certified present

#print axioms certifiedGroup19

end FiniteTopology.SharpFiveResidual.Bind345
