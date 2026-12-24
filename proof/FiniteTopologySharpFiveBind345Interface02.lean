module

public import FiniteTopologySharpFiveBind345Append
public import FiniteTopologySharpRise345Rows0008
public import FiniteTopologySharpRise345Rows0009
public import FiniteTopologySharpRise345Rows0010
public import FiniteTopologySharpRise345Rows0011
import FiniteTopologySharpFiveBind345G08
import FiniteTopologySharpFiveBind345G09
import FiniteTopologySharpFiveBind345G10
import FiniteTopologySharpFiveBind345G11

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem certifiedGroup08 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0008) : CertifiedRow r :=
  Group08.certified present

#print axioms certifiedGroup08

theorem certifiedGroup09 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0009) : CertifiedRow r :=
  Group09.certified present

#print axioms certifiedGroup09

theorem certifiedGroup10 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0010) : CertifiedRow r :=
  Group10.certified present

#print axioms certifiedGroup10

theorem certifiedGroup11 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0011) : CertifiedRow r :=
  Group11.certified present

#print axioms certifiedGroup11

end FiniteTopology.SharpFiveResidual.Bind345
