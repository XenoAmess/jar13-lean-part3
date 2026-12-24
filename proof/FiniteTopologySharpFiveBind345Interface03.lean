module

public import FiniteTopologySharpFiveBind345Append
public import FiniteTopologySharpRise345Rows0012
public import FiniteTopologySharpRise345Rows0013
public import FiniteTopologySharpRise345Rows0014
public import FiniteTopologySharpRise345Rows0015
import FiniteTopologySharpFiveBind345G12
import FiniteTopologySharpFiveBind345G13
import FiniteTopologySharpFiveBind345G14
import FiniteTopologySharpFiveBind345G15

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem certifiedGroup12 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0012) : CertifiedRow r :=
  Group12.certified present

#print axioms certifiedGroup12

theorem certifiedGroup13 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0013) : CertifiedRow r :=
  Group13.certified present

#print axioms certifiedGroup13

theorem certifiedGroup14 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0014) : CertifiedRow r :=
  Group14.certified present

#print axioms certifiedGroup14

theorem certifiedGroup15 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0015) : CertifiedRow r :=
  Group15.certified present

#print axioms certifiedGroup15

end FiniteTopology.SharpFiveResidual.Bind345
