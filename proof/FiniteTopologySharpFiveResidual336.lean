module

public import FiniteTopologySharpFiveResidual33600
public import FiniteTopologySharpFiveResidual33601
public import FiniteTopologySharpFiveResidual33602
public import FiniteTopologySharpFiveResidual33603
public import FiniteTopologySharpFiveResidual33604
public import FiniteTopologySharpFiveResidual33605
public import FiniteTopologySharpFiveResidual33606
public import FiniteTopologySharpFiveResidual33607
public import FiniteTopologySharpFiveResidual33608
public import FiniteTopologySharpFiveResidual33609
public import FiniteTopologySharpFiveResidual33610
public import FiniteTopologySharpFiveResidual33611
public import FiniteTopologySharpFiveResidual33612
public import FiniteTopologySharpFiveResidual33613
public import FiniteTopologySharpFiveResidual33614
public import FiniteTopologySharpFiveResidual33615
public import FiniteTopologySharpFiveResidual33616
public import FiniteTopologySharpFiveResidual33617
public import FiniteTopologySharpFiveResidual33618
public import FiniteTopologySharpFiveResidual33619
public import FiniteTopologySharpFiveResidual33620

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Shape336

def rows : List Row :=
  Batch00.rows ++
  Batch01.rows ++
  Batch02.rows ++
  Batch03.rows ++
  Batch04.rows ++
  Batch05.rows ++
  Batch06.rows ++
  Batch07.rows ++
  Batch08.rows ++
  Batch09.rows ++
  Batch10.rows ++
  Batch11.rows ++
  Batch12.rows ++
  Batch13.rows ++
  Batch14.rows ++
  Batch15.rows ++
  Batch16.rows ++
  Batch17.rows ++
  Batch18.rows ++
  Batch19.rows ++
  Batch20.rows

theorem checked : rows.all Row.check = true := by
  simp only [rows, List.all_append, Bool.true_and,
    Batch00.checked,
    Batch01.checked,
    Batch02.checked,
    Batch03.checked,
    Batch04.checked,
    Batch05.checked,
    Batch06.checked,
    Batch07.checked,
    Batch08.checked,
    Batch09.checked,
    Batch10.checked,
    Batch11.checked,
    Batch12.checked,
    Batch13.checked,
    Batch14.checked,
    Batch15.checked,
    Batch16.checked,
    Batch17.checked,
    Batch18.checked,
    Batch19.checked,
    Batch20.checked]

#print axioms checked

end FiniteTopology.SharpFiveResidual.Shape336
