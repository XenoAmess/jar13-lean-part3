module

public import FiniteTopologySharpRise336ArchivedRoster
public import FiniteTopologySharpFiveBind336OrdinaryG00
public import FiniteTopologySharpFiveBind336OrdinaryG01
public import FiniteTopologySharpFiveBind336OrdinaryG02
public import FiniteTopologySharpFiveBind336OrdinaryG03
public import FiniteTopologySharpFiveBind336OrdinaryG04
public import FiniteTopologySharpFiveBind336OrdinaryG05
public import FiniteTopologySharpFiveBind336OrdinaryG06
public import FiniteTopologySharpFiveBind336OrdinaryG07
public import FiniteTopologySharpFiveBind336OrdinaryG08
public import FiniteTopologySharpFiveBind336OrdinaryG09
public import FiniteTopologySharpFiveBind336OrdinaryG10
public import FiniteTopologySharpFiveBind336OrdinaryG11

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary

set_option maxRecDepth 50000
set_option maxHeartbeats 0

/-- The 62 remaining rows in the order they occur in the public archive. -/
def residualRows : List Rows := Group00.remaining ++ (Group01.remaining ++ (Group02.remaining ++ (Group03.remaining ++ (Group04.remaining ++ (Group05.remaining ++ (Group06.remaining ++ (Group07.remaining ++ (Group08.remaining ++ (Group09.remaining ++ (Group10.remaining ++ (Group11.remaining)))))))))))

theorem residualRows_eq : residualRows = [
  [4056, 4072, 3632, 3584, 2560, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 3632, 2560, 3584, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 3888, 3584, 2560, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 3888, 2560, 3584, 3072, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 3888, 3840, 2560, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 3888, 2816, 3584, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 3888, 3584, 2816, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 3888, 2560, 3840, 3072, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 3888, 2560, 3328, 3584, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 3584, 2560, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 2560, 3584, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 3840, 2560, 3072, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 4016, 2816, 3584, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 3584, 2816, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 2560, 3840, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 2560, 3328, 3584, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 4016, 3968, 2560, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 2944, 3584, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 3712, 2816, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 2688, 3840, 3072, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 4016, 2688, 3328, 3584, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 3584, 2944, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 2560, 3968, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 2560, 3456, 3584, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 4016, 3328, 2432, 3584, 0, 0, 0, 0, 0, 0], [4056, 4072, 4016, 2304, 3456, 3584, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 3584, 2560, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 3840, 2560, 3072, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 4080, 2816, 3584, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 3968, 2560, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 2944, 3584, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 3712, 2816, 3072, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 4080, 2688, 3328, 3584, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 4032, 2560, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 3008, 3584, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 3776, 2816, 3072, 0, 0, 0, 0, 0, 0],
  [4056, 4072, 4080, 2752, 3840, 3072, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 2752, 3328, 3584, 0, 0, 0, 0, 0, 0], [4056, 4072, 4080, 3392, 2432, 3584, 0, 0, 0, 0, 0, 0], [4088, 4072, 3632, 1536, 2560, 3072, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 3888, 1536, 2560, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 3888, 1792, 2560, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 3888, 1536, 2816, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 4016, 1536, 2560, 3072, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4016, 1792, 2560, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 4016, 1536, 2816, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 4016, 1920, 2560, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 4016, 1664, 2816, 3072, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4016, 1536, 2944, 3072, 0, 0, 0, 0, 0, 0], [3640, 4072, 4080, 1536, 2560, 3072, 0, 0, 0, 0, 0, 0], [3896, 4072, 4080, 1536, 2560, 3072, 0, 0, 0, 0, 0, 0], [3896, 4072, 4080, 1792, 2560, 3072, 0, 0, 0, 0, 0, 0],
  [4024, 4072, 4080, 1536, 2560, 3072, 0, 0, 0, 0, 0, 0], [4024, 4072, 4080, 1792, 2560, 3072, 0, 0, 0, 0, 0, 0], [4024, 4072, 4080, 1920, 2560, 3072, 0, 0, 0, 0, 0, 0], [4024, 4072, 4080, 1664, 2816, 3072, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4080, 1536, 2560, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 4080, 1792, 2560, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 4080, 1920, 2560, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 4080, 1664, 2816, 3072, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4080, 1984, 2560, 3072, 0, 0, 0, 0, 0, 0], [4088, 4072, 4080, 1728, 2816, 3072, 0, 0, 0, 0, 0, 0]
] := rfl

theorem residualRows_length : residualRows.length = 62 := rfl

theorem ordinary_positions_count : HighTarget.Shape336.archivedRows.size - residualRows.length = 10623 := by
  rw [HighTarget.Shape336.archivedRows_size, residualRows_length]

theorem every_archived_row_covered : CoveredArray HighTarget.Shape336.archivedRows residualRows :=
  (coveredArrayAppend Group00.covered (coveredArrayAppend Group01.covered (coveredArrayAppend Group02.covered (coveredArrayAppend Group03.covered (coveredArrayAppend Group04.covered (coveredArrayAppend Group05.covered (coveredArrayAppend Group06.covered (coveredArrayAppend Group07.covered (coveredArrayAppend Group08.covered (coveredArrayAppend Group09.covered (coveredArrayAppend Group10.covered Group11.covered)))))))))))

theorem archived_nonresidual_certified {r : Rows} (listed : r ∈ HighTarget.Shape336.archivedRows)
    (ordinary : r ∉ residualRows) : CertifiedRow r :=
  (every_archived_row_covered listed).elim id (fun pending => (ordinary pending).elim)

theorem every_archived_row_certified_of_residual
    (checked : ∀ {r : Rows}, r ∈ residualRows → CertifiedRow r)
    {r : Rows} (listed : r ∈ HighTarget.Shape336.archivedRows) : CertifiedRow r :=
  (every_archived_row_covered listed).elim id checked

#print axioms every_archived_row_covered
#print axioms archived_nonresidual_certified
#print axioms every_archived_row_certified_of_residual

end FiniteTopology.SharpFiveResidual.Bind336Ordinary
