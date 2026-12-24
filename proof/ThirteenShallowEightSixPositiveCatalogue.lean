module

public import ThirteenShallowEightSixPositiveRows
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
public import ThirteenShallowEightLowerActual15
public import ThirteenShallowEightLowerActual16

@[expose] public section

namespace ThirteenShallowEightLowerTargets.Six

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 26000

def categorizedRows : List Rows := [
LowerPositives.Q000.source0Rows,
  LowerPositives.Q002.source0Rows,
  LowerPositives.Q005.source0Rows,
  LowerPositives.Q007.source0Rows,
  LowerPositives.Q008.source0Rows,
  LowerPositives.Q009.source0Rows,
  LowerPositives.Q010.source0Rows,
  LowerPositives.Q014.source0Rows,
  LowerPositives.Q015.source0Rows,
  LowerPositives.Q016.source0Rows,
  LowerPositives.Q017.source0Rows,
  LowerPositives.Q020.source0Rows,
  LowerPositives.Q023.source0Rows,
  LowerPositives.Q024.source0Rows,
  LowerPositives.Q025.source0Rows,
  LowerPositives.Q028.source0Rows,
  LowerPositives.Q029.source0Rows,
  LowerPositives.Q034.source0Rows,
  LowerPositives.Q037.source0Rows,
  LowerPositives.Q038.source0Rows,
  LowerPositives.Q039.source0Rows,
  LowerPositives.Q040.source0Rows,
  LowerPositives.Q042.source0Rows,
  LowerPositives.Q047.source0Rows,
  LowerPositives.Q051.source0Rows,
  LowerPositives.Q053.source0Rows,
  LowerPositives.Q054.source0Rows,
  LowerPositives.Q058.source0Rows,
  LowerPositives.Q059.source0Rows,
  LowerPositives.Q060.source0Rows,
  LowerPositives.Q061.source0Rows,
  LowerPositives.Q062.source0Rows,
  LowerPositives.Q063.source0Rows,
  LowerPositives.Q064.source0Rows,
  LowerPositives.Q065.source0Rows,
  LowerPositives.Q066.source0Rows
]

theorem same_rows : rows = categorizedRows := by decide +kernel

theorem each_row_realized {row : Rows} (listed : row ∈ rows) :
    ∃ ord : StrictOrder 13 row, MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 6 1 ∧
      NoSameColorBeat (fun x : CategoryOrder ord => x = (show CategoryOrder ord from (12 : Fin 13))) := by
  rw [same_rows] at listed
  simp only [categorizedRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨LowerPositives.Q000.source0Order,LowerPositives.Q000.actual_profile,LowerPositives.Q000.marked_irreducible⟩
  · exact ⟨LowerPositives.Q002.source0Order,LowerPositives.Q002.actual_profile,LowerPositives.Q002.marked_irreducible⟩
  · exact ⟨LowerPositives.Q005.source0Order,LowerPositives.Q005.actual_profile,LowerPositives.Q005.marked_irreducible⟩
  · exact ⟨LowerPositives.Q007.source0Order,LowerPositives.Q007.actual_profile,LowerPositives.Q007.marked_irreducible⟩
  · exact ⟨LowerPositives.Q008.source0Order,LowerPositives.Q008.actual_profile,LowerPositives.Q008.marked_irreducible⟩
  · exact ⟨LowerPositives.Q009.source0Order,LowerPositives.Q009.actual_profile,LowerPositives.Q009.marked_irreducible⟩
  · exact ⟨LowerPositives.Q010.source0Order,LowerPositives.Q010.actual_profile,LowerPositives.Q010.marked_irreducible⟩
  · exact ⟨LowerPositives.Q014.source0Order,LowerPositives.Q014.actual_profile,LowerPositives.Q014.marked_irreducible⟩
  · exact ⟨LowerPositives.Q015.source0Order,LowerPositives.Q015.actual_profile,LowerPositives.Q015.marked_irreducible⟩
  · exact ⟨LowerPositives.Q016.source0Order,LowerPositives.Q016.actual_profile,LowerPositives.Q016.marked_irreducible⟩
  · exact ⟨LowerPositives.Q017.source0Order,LowerPositives.Q017.actual_profile,LowerPositives.Q017.marked_irreducible⟩
  · exact ⟨LowerPositives.Q020.source0Order,LowerPositives.Q020.actual_profile,LowerPositives.Q020.marked_irreducible⟩
  · exact ⟨LowerPositives.Q023.source0Order,LowerPositives.Q023.actual_profile,LowerPositives.Q023.marked_irreducible⟩
  · exact ⟨LowerPositives.Q024.source0Order,LowerPositives.Q024.actual_profile,LowerPositives.Q024.marked_irreducible⟩
  · exact ⟨LowerPositives.Q025.source0Order,LowerPositives.Q025.actual_profile,LowerPositives.Q025.marked_irreducible⟩
  · exact ⟨LowerPositives.Q028.source0Order,LowerPositives.Q028.actual_profile,LowerPositives.Q028.marked_irreducible⟩
  · exact ⟨LowerPositives.Q029.source0Order,LowerPositives.Q029.actual_profile,LowerPositives.Q029.marked_irreducible⟩
  · exact ⟨LowerPositives.Q034.source0Order,LowerPositives.Q034.actual_profile,LowerPositives.Q034.marked_irreducible⟩
  · exact ⟨LowerPositives.Q037.source0Order,LowerPositives.Q037.actual_profile,LowerPositives.Q037.marked_irreducible⟩
  · exact ⟨LowerPositives.Q038.source0Order,LowerPositives.Q038.actual_profile,LowerPositives.Q038.marked_irreducible⟩
  · exact ⟨LowerPositives.Q039.source0Order,LowerPositives.Q039.actual_profile,LowerPositives.Q039.marked_irreducible⟩
  · exact ⟨LowerPositives.Q040.source0Order,LowerPositives.Q040.actual_profile,LowerPositives.Q040.marked_irreducible⟩
  · exact ⟨LowerPositives.Q042.source0Order,LowerPositives.Q042.actual_profile,LowerPositives.Q042.marked_irreducible⟩
  · exact ⟨LowerPositives.Q047.source0Order,LowerPositives.Q047.actual_profile,LowerPositives.Q047.marked_irreducible⟩
  · exact ⟨LowerPositives.Q051.source0Order,LowerPositives.Q051.actual_profile,LowerPositives.Q051.marked_irreducible⟩
  · exact ⟨LowerPositives.Q053.source0Order,LowerPositives.Q053.actual_profile,LowerPositives.Q053.marked_irreducible⟩
  · exact ⟨LowerPositives.Q054.source0Order,LowerPositives.Q054.actual_profile,LowerPositives.Q054.marked_irreducible⟩
  · exact ⟨LowerPositives.Q058.source0Order,LowerPositives.Q058.actual_profile,LowerPositives.Q058.marked_irreducible⟩
  · exact ⟨LowerPositives.Q059.source0Order,LowerPositives.Q059.actual_profile,LowerPositives.Q059.marked_irreducible⟩
  · exact ⟨LowerPositives.Q060.source0Order,LowerPositives.Q060.actual_profile,LowerPositives.Q060.marked_irreducible⟩
  · exact ⟨LowerPositives.Q061.source0Order,LowerPositives.Q061.actual_profile,LowerPositives.Q061.marked_irreducible⟩
  · exact ⟨LowerPositives.Q062.source0Order,LowerPositives.Q062.actual_profile,LowerPositives.Q062.marked_irreducible⟩
  · exact ⟨LowerPositives.Q063.source0Order,LowerPositives.Q063.actual_profile,LowerPositives.Q063.marked_irreducible⟩
  · exact ⟨LowerPositives.Q064.source0Order,LowerPositives.Q064.actual_profile,LowerPositives.Q064.marked_irreducible⟩
  · exact ⟨LowerPositives.Q065.source0Order,LowerPositives.Q065.actual_profile,LowerPositives.Q065.marked_irreducible⟩
  · exact ⟨LowerPositives.Q066.source0Order,LowerPositives.Q066.actual_profile,LowerPositives.Q066.marked_irreducible⟩

#print axioms each_row_realized

end ThirteenShallowEightLowerTargets.Six
