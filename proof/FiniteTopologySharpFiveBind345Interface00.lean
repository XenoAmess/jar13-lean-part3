module

public import FiniteTopologySharpFiveBind345Append
public import FiniteTopologySharpRise345Rows0000
public import FiniteTopologySharpRise345Rows0001
public import FiniteTopologySharpRise345Rows0002
public import FiniteTopologySharpRise345Rows0003
import FiniteTopologySharpFiveBind345G00
import FiniteTopologySharpFiveBind345G01
import FiniteTopologySharpFiveBind345G02
import FiniteTopologySharpFiveBind345G03

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem certifiedGroup00 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0000) : CertifiedRow r :=
  Group00.certified present

#print axioms certifiedGroup00

theorem certifiedGroup01 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0001) : CertifiedRow r :=
  Group01.certified present

#print axioms certifiedGroup01

theorem certifiedGroup02 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0002) : CertifiedRow r :=
  Group02.certified present

#print axioms certifiedGroup02

theorem certifiedGroup03 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0003) : CertifiedRow r :=
  Group03.certified present

#print axioms certifiedGroup03

end FiniteTopology.SharpFiveResidual.Bind345
