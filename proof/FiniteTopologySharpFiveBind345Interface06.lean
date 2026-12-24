module

public import FiniteTopologySharpFiveBind345Append
public import FiniteTopologySharpRise345Rows0024
public import FiniteTopologySharpRise345Rows0025
public import FiniteTopologySharpRise345Rows0026
public import FiniteTopologySharpRise345Rows0027
import FiniteTopologySharpFiveBind345G24
import FiniteTopologySharpFiveBind345G25
import FiniteTopologySharpFiveBind345G26
import FiniteTopologySharpFiveBind345G27

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem certifiedGroup24 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0024) : CertifiedRow r :=
  Group24.certified present

#print axioms certifiedGroup24

theorem certifiedGroup25 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0025) : CertifiedRow r :=
  Group25.certified present

#print axioms certifiedGroup25

theorem certifiedGroup26 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0026) : CertifiedRow r :=
  Group26.certified present

#print axioms certifiedGroup26

theorem certifiedGroup27 {r : Rows}
    (present : r ∈ HighTarget.Shape345.rows0027) : CertifiedRow r :=
  Group27.certified present

#print axioms certifiedGroup27

end FiniteTopology.SharpFiveResidual.Bind345
