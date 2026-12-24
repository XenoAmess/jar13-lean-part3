module

public import ThirteenShallowEightFivePositiveRows
public import ThirteenShallowEightLowerActual00
public import ThirteenShallowEightLowerActual01
public import ThirteenShallowEightLowerActual02
public import ThirteenShallowEightLowerActual03
public import ThirteenShallowEightLowerActual04
public import ThirteenShallowEightLowerActual05
public import ThirteenShallowEightLowerActual06
public import ThirteenShallowEightLowerActual07
public import ThirteenShallowEightLowerActual08
public import ThirteenShallowEightLowerActual09
public import ThirteenShallowEightLowerActual10
public import ThirteenShallowEightLowerActual11
public import ThirteenShallowEightLowerActual12
public import ThirteenShallowEightLowerActual13
public import ThirteenShallowEightLowerActual14

@[expose] public section

namespace ThirteenShallowEightLowerTargets.Five

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 26000

def categorizedRows : List Rows := [
LowerPositives.Q001.source0Rows,
  LowerPositives.Q003.source0Rows,
  LowerPositives.Q004.source0Rows,
  LowerPositives.Q006.source0Rows,
  LowerPositives.Q011.source0Rows,
  LowerPositives.Q012.source0Rows,
  LowerPositives.Q013.source0Rows,
  LowerPositives.Q018.source0Rows,
  LowerPositives.Q019.source0Rows,
  LowerPositives.Q021.source0Rows,
  LowerPositives.Q022.source0Rows,
  LowerPositives.Q026.source0Rows,
  LowerPositives.Q027.source0Rows,
  LowerPositives.Q030.source0Rows,
  LowerPositives.Q031.source0Rows,
  LowerPositives.Q032.source0Rows,
  LowerPositives.Q033.source0Rows,
  LowerPositives.Q035.source0Rows,
  LowerPositives.Q036.source0Rows,
  LowerPositives.Q041.source0Rows,
  LowerPositives.Q043.source0Rows,
  LowerPositives.Q044.source0Rows,
  LowerPositives.Q045.source0Rows,
  LowerPositives.Q046.source0Rows,
  LowerPositives.Q048.source0Rows,
  LowerPositives.Q049.source0Rows,
  LowerPositives.Q050.source0Rows,
  LowerPositives.Q052.source0Rows,
  LowerPositives.Q055.source0Rows,
  LowerPositives.Q056.source0Rows,
  LowerPositives.Q057.source0Rows
]

theorem same_rows : rows = categorizedRows := by decide +kernel

theorem each_row_realized {row : Rows} (listed : row ∈ rows) :
    ∃ ord : StrictOrder 13 row, MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 5 1 ∧
      NoSameColorBeat (fun x : CategoryOrder ord => x = (show CategoryOrder ord from (12 : Fin 13))) := by
  rw [same_rows] at listed
  simp only [categorizedRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨LowerPositives.Q001.source0Order,LowerPositives.Q001.actual_profile,LowerPositives.Q001.marked_irreducible⟩
  · exact ⟨LowerPositives.Q003.source0Order,LowerPositives.Q003.actual_profile,LowerPositives.Q003.marked_irreducible⟩
  · exact ⟨LowerPositives.Q004.source0Order,LowerPositives.Q004.actual_profile,LowerPositives.Q004.marked_irreducible⟩
  · exact ⟨LowerPositives.Q006.source0Order,LowerPositives.Q006.actual_profile,LowerPositives.Q006.marked_irreducible⟩
  · exact ⟨LowerPositives.Q011.source0Order,LowerPositives.Q011.actual_profile,LowerPositives.Q011.marked_irreducible⟩
  · exact ⟨LowerPositives.Q012.source0Order,LowerPositives.Q012.actual_profile,LowerPositives.Q012.marked_irreducible⟩
  · exact ⟨LowerPositives.Q013.source0Order,LowerPositives.Q013.actual_profile,LowerPositives.Q013.marked_irreducible⟩
  · exact ⟨LowerPositives.Q018.source0Order,LowerPositives.Q018.actual_profile,LowerPositives.Q018.marked_irreducible⟩
  · exact ⟨LowerPositives.Q019.source0Order,LowerPositives.Q019.actual_profile,LowerPositives.Q019.marked_irreducible⟩
  · exact ⟨LowerPositives.Q021.source0Order,LowerPositives.Q021.actual_profile,LowerPositives.Q021.marked_irreducible⟩
  · exact ⟨LowerPositives.Q022.source0Order,LowerPositives.Q022.actual_profile,LowerPositives.Q022.marked_irreducible⟩
  · exact ⟨LowerPositives.Q026.source0Order,LowerPositives.Q026.actual_profile,LowerPositives.Q026.marked_irreducible⟩
  · exact ⟨LowerPositives.Q027.source0Order,LowerPositives.Q027.actual_profile,LowerPositives.Q027.marked_irreducible⟩
  · exact ⟨LowerPositives.Q030.source0Order,LowerPositives.Q030.actual_profile,LowerPositives.Q030.marked_irreducible⟩
  · exact ⟨LowerPositives.Q031.source0Order,LowerPositives.Q031.actual_profile,LowerPositives.Q031.marked_irreducible⟩
  · exact ⟨LowerPositives.Q032.source0Order,LowerPositives.Q032.actual_profile,LowerPositives.Q032.marked_irreducible⟩
  · exact ⟨LowerPositives.Q033.source0Order,LowerPositives.Q033.actual_profile,LowerPositives.Q033.marked_irreducible⟩
  · exact ⟨LowerPositives.Q035.source0Order,LowerPositives.Q035.actual_profile,LowerPositives.Q035.marked_irreducible⟩
  · exact ⟨LowerPositives.Q036.source0Order,LowerPositives.Q036.actual_profile,LowerPositives.Q036.marked_irreducible⟩
  · exact ⟨LowerPositives.Q041.source0Order,LowerPositives.Q041.actual_profile,LowerPositives.Q041.marked_irreducible⟩
  · exact ⟨LowerPositives.Q043.source0Order,LowerPositives.Q043.actual_profile,LowerPositives.Q043.marked_irreducible⟩
  · exact ⟨LowerPositives.Q044.source0Order,LowerPositives.Q044.actual_profile,LowerPositives.Q044.marked_irreducible⟩
  · exact ⟨LowerPositives.Q045.source0Order,LowerPositives.Q045.actual_profile,LowerPositives.Q045.marked_irreducible⟩
  · exact ⟨LowerPositives.Q046.source0Order,LowerPositives.Q046.actual_profile,LowerPositives.Q046.marked_irreducible⟩
  · exact ⟨LowerPositives.Q048.source0Order,LowerPositives.Q048.actual_profile,LowerPositives.Q048.marked_irreducible⟩
  · exact ⟨LowerPositives.Q049.source0Order,LowerPositives.Q049.actual_profile,LowerPositives.Q049.marked_irreducible⟩
  · exact ⟨LowerPositives.Q050.source0Order,LowerPositives.Q050.actual_profile,LowerPositives.Q050.marked_irreducible⟩
  · exact ⟨LowerPositives.Q052.source0Order,LowerPositives.Q052.actual_profile,LowerPositives.Q052.marked_irreducible⟩
  · exact ⟨LowerPositives.Q055.source0Order,LowerPositives.Q055.actual_profile,LowerPositives.Q055.marked_irreducible⟩
  · exact ⟨LowerPositives.Q056.source0Order,LowerPositives.Q056.actual_profile,LowerPositives.Q056.marked_irreducible⟩
  · exact ⟨LowerPositives.Q057.source0Order,LowerPositives.Q057.actual_profile,LowerPositives.Q057.marked_irreducible⟩

#print axioms each_row_realized

end ThirteenShallowEightLowerTargets.Five
