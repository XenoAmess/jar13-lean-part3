module

public import FiniteTopologySharpFiveBind345Append
public import FiniteTopologySharpRise345Rows0004
public import FiniteTopologySharpRise345Rows0005
public import FiniteTopologySharpRise345Rows0006
public import FiniteTopologySharpRise345Rows0007
import FiniteTopologySharpFiveBind345G04
import FiniteTopologySharpFiveBind345G05
import FiniteTopologySharpFiveBind345G06
import FiniteTopologySharpFiveBind345G07

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem certifiedGroup04 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0004) : CertifiedRow r :=
  Group04.certified present

#print axioms certifiedGroup04

theorem certifiedGroup05 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0005) : CertifiedRow r :=
  Group05.certified present

#print axioms certifiedGroup05

theorem certifiedGroup06 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0006) : CertifiedRow r :=
  Group06.certified present

#print axioms certifiedGroup06

theorem certifiedGroup07 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0007) : CertifiedRow r :=
  Group07.certified present

#print axioms certifiedGroup07

end FiniteTopology.SharpFiveResidual.Bind345
