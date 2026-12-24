module

public import ThirteenElevenCoreFinalSupport
public import ThirteenElevenCoreRealizedRows00
public import ThirteenElevenCoreRealizedRows01
public import ThirteenElevenCoreRealizedRows02
public import ThirteenElevenCoreRealizedRows03

@[expose] public section

namespace ThirteenElevenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 25000

def realizedChainRows : List Rows := [
Realized.Q00.row0,
  Realized.Q01.row0,
  Realized.Q02.row0,
  Realized.Q03.row0,
  Realized.Q04.row0,
  Realized.Q05.row0,
  Realized.Q06.row0,
  Realized.Q07.row0,
  Realized.Q08.row0,
  Realized.Q09.row0,
  Realized.Q10.row0,
  Realized.Q11.row0,
  Realized.Q12.row0,
  Realized.Q13.row0,
  Realized.Q14.row0
]

theorem all_catalogue_has_core {r : Rows} (found : r ∈ catalogueRows) (ord : StrictOrder 13 r) :
    BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have correct : catalogueRows = realizedChainRows := by decide +kernel
  rw [correct] at found
  simp only [realizedChainRows,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Realized.Q00.check ord
  · exact Realized.Q01.check ord
  · exact Realized.Q02.check ord
  · exact Realized.Q03.check ord
  · exact Realized.Q04.check ord
  · exact Realized.Q05.check ord
  · exact Realized.Q06.check ord
  · exact Realized.Q07.check ord
  · exact Realized.Q08.check ord
  · exact Realized.Q09.check ord
  · exact Realized.Q10.check ord
  · exact Realized.Q11.check ord
  · exact Realized.Q12.check ord
  · exact Realized.Q13.check ord
  · exact Realized.Q14.check ord

theorem each_row_realized {r : Rows} (found : r ∈ catalogueRows) :
    ∃ ord : StrictOrder 13 r, MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1 ∧
      NoSameColorBeat (fun x : CategoryOrder ord => x = (show CategoryOrder ord from (12 : Fin 13))) ∧
      BeatChainToNoBeat 2 (CategoryOrder ord) := by
  obtain ⟨ord,profile,irred⟩ := ThirteenShallowEightSeven.realized_rows_positive (catalogue_sublist.subset found)
  exact ⟨ord,profile,irred,all_catalogue_has_core found ord⟩

#print axioms each_row_realized

end ThirteenElevenCore.FinalRoutes
