module

public import ThirteenOneBeatRealizedCoreProof00
public import ThirteenOneBeatRealizedCoreProof01
public import ThirteenOneBeatRealizedCoreProof02
public import ThirteenOneBeatRealizedCoreProof03
public import ThirteenOneBeatRealizedCoreProof04
public import ThirteenOneBeatRealizedCoreProof05

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def oneBeatCatalogueRows : List Rows := [
Realized.Q00.rows,
  Realized.Q01.rows,
  Realized.Q02.rows,
  Realized.Q03.rows,
  Realized.Q04.rows,
  Realized.Q05.rows,
  Realized.Q06.rows,
  Realized.Q07.rows,
  Realized.Q08.rows,
  Realized.Q09.rows,
  Realized.Q10.rows,
  Realized.Q11.rows,
  Realized.Q12.rows,
  Realized.Q13.rows,
  Realized.Q14.rows,
  Realized.Q15.rows,
  Realized.Q16.rows,
  Realized.Q17.rows,
  Realized.Q18.rows,
  Realized.Q19.rows,
  Realized.Q20.rows,
  Realized.Q21.rows,
  Realized.Q22.rows,
  Realized.Q23.rows,
  Realized.Q24.rows,
  Realized.Q25.rows,
  Realized.Q26.rows,
  Realized.Q27.rows,
  Realized.Q28.rows,
  Realized.Q29.rows,
  Realized.Q30.rows,
  Realized.Q31.rows,
  Realized.Q32.rows,
  Realized.Q33.rows,
  Realized.Q34.rows,
  Realized.Q35.rows,
  Realized.Q36.rows,
  Realized.Q37.rows,
  Realized.Q38.rows,
  Realized.Q39.rows,
  Realized.Q40.rows,
  Realized.Q41.rows,
  Realized.Q42.rows,
  Realized.Q43.rows
]

theorem realization_count : oneBeatCatalogueRows.length = 44 := rfl

theorem catalogue_sublist : oneBeatCatalogueRows.Sublist ThirteenShallowEightSeven.realizedRows := by decide +kernel

theorem each_row_has_oneBeat_core {r : Rows} (listed : r ∈ oneBeatCatalogueRows) (ord : StrictOrder 13 r) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} := by
  simp only [oneBeatCatalogueRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Realized.Q00.has_core ord
  · exact Realized.Q01.has_core ord
  · exact Realized.Q02.has_core ord
  · exact Realized.Q03.has_core ord
  · exact Realized.Q04.has_core ord
  · exact Realized.Q05.has_core ord
  · exact Realized.Q06.has_core ord
  · exact Realized.Q07.has_core ord
  · exact Realized.Q08.has_core ord
  · exact Realized.Q09.has_core ord
  · exact Realized.Q10.has_core ord
  · exact Realized.Q11.has_core ord
  · exact Realized.Q12.has_core ord
  · exact Realized.Q13.has_core ord
  · exact Realized.Q14.has_core ord
  · exact Realized.Q15.has_core ord
  · exact Realized.Q16.has_core ord
  · exact Realized.Q17.has_core ord
  · exact Realized.Q18.has_core ord
  · exact Realized.Q19.has_core ord
  · exact Realized.Q20.has_core ord
  · exact Realized.Q21.has_core ord
  · exact Realized.Q22.has_core ord
  · exact Realized.Q23.has_core ord
  · exact Realized.Q24.has_core ord
  · exact Realized.Q25.has_core ord
  · exact Realized.Q26.has_core ord
  · exact Realized.Q27.has_core ord
  · exact Realized.Q28.has_core ord
  · exact Realized.Q29.has_core ord
  · exact Realized.Q30.has_core ord
  · exact Realized.Q31.has_core ord
  · exact Realized.Q32.has_core ord
  · exact Realized.Q33.has_core ord
  · exact Realized.Q34.has_core ord
  · exact Realized.Q35.has_core ord
  · exact Realized.Q36.has_core ord
  · exact Realized.Q37.has_core ord
  · exact Realized.Q38.has_core ord
  · exact Realized.Q39.has_core ord
  · exact Realized.Q40.has_core ord
  · exact Realized.Q41.has_core ord
  · exact Realized.Q42.has_core ord
  · exact Realized.Q43.has_core ord

theorem each_row_realized {r : Rows} (listed : r ∈ oneBeatCatalogueRows) :
    ∃ ord : StrictOrder 13 r, MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1 ∧
      NoSameColorBeat (fun z : CategoryOrder ord => z = (show CategoryOrder ord from (12 : Fin 13))) ∧
      ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} := by
  obtain ⟨ord,actual,irred⟩ := ThirteenShallowEightSeven.realized_rows_positive (catalogue_sublist.subset listed)
  exact ⟨ord,actual,irred,each_row_has_oneBeat_core listed ord⟩

theorem catalogue_pairwise_nonisomorphic :
    oneBeatCatalogueRows.Pairwise (fun a b => ∀ (left : StrictOrder 13 a) (right : StrictOrder 13 b),
      ¬ ∃ iso : CategoryOrder left ≃o CategoryOrder right,
        iso (show CategoryOrder left from (12 : Fin 13)) = (show CategoryOrder right from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.realized_rows_pairwise_nonisomorphic.sublist catalogue_sublist

#print axioms realization_count
#print axioms each_row_realized
#print axioms catalogue_pairwise_nonisomorphic

end ThirteenNoBeatLayout.OneBeatCore
