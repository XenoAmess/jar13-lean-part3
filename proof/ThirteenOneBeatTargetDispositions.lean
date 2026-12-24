module

public import ThirteenOneBeatRealizedCatalogue
public import ThirteenOneBeatEndpointExclude00
public import ThirteenOneBeatEndpointExclude01
public import ThirteenOneBeatEndpointExclude02
public import ThirteenOneBeatEndpointExclude03
public import ThirteenOneBeatEndpointExclude04
public import ThirteenOneBeatEndpointExclude05
public import ThirteenOneBeatEndpointExclude06
public import ThirteenOneBeatEndpointExclude07
public import ThirteenOneBeatEndpointExclude08
public import ThirteenOneBeatEndpointExclude09
public import ThirteenOneBeatEndpointExclude10
public import ThirteenOneBeatEndpointExclude11
public import ThirteenOneBeatEndpointExclude12
public import ThirteenOneBeatEndpointExclude13
public import ThirteenOneBeatEndpointExclude14
public import ThirteenOneBeatEndpointExclude15
public import ThirteenOneBeatEndpointExclude16
public import ThirteenOneBeatEndpointExclude17

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def ordinaryRejectedRows : List Rows := [
EndpointExclusion.Q00.sourceRows,
  EndpointExclusion.Q01.sourceRows,
  EndpointExclusion.Q02.sourceRows,
  EndpointExclusion.Q03.sourceRows,
  EndpointExclusion.Q04.sourceRows,
  EndpointExclusion.Q05.sourceRows,
  EndpointExclusion.Q06.sourceRows,
  EndpointExclusion.Q07.sourceRows,
  EndpointExclusion.Q08.sourceRows,
  EndpointExclusion.Q09.sourceRows,
  EndpointExclusion.Q10.sourceRows,
  EndpointExclusion.Q11.sourceRows,
  EndpointExclusion.Q12.sourceRows,
  EndpointExclusion.Q13.sourceRows,
  EndpointExclusion.Q14.sourceRows,
  EndpointExclusion.Q15.sourceRows,
  EndpointExclusion.Q16.sourceRows,
  EndpointExclusion.Q17.sourceRows,
  EndpointExclusion.Q18.sourceRows,
  EndpointExclusion.Q19.sourceRows,
  EndpointExclusion.Q20.sourceRows,
  EndpointExclusion.Q21.sourceRows,
  EndpointExclusion.Q22.sourceRows,
  EndpointExclusion.Q23.sourceRows,
  EndpointExclusion.Q24.sourceRows,
  EndpointExclusion.Q25.sourceRows,
  EndpointExclusion.Q26.sourceRows,
  EndpointExclusion.Q27.sourceRows,
  EndpointExclusion.Q28.sourceRows,
  EndpointExclusion.Q29.sourceRows,
  EndpointExclusion.Q30.sourceRows,
  EndpointExclusion.Q31.sourceRows,
  EndpointExclusion.Q32.sourceRows,
  EndpointExclusion.Q33.sourceRows,
  EndpointExclusion.Q34.sourceRows,
  EndpointExclusion.Q35.sourceRows,
  EndpointExclusion.Q36.sourceRows,
  EndpointExclusion.Q37.sourceRows,
  EndpointExclusion.Q38.sourceRows,
  EndpointExclusion.Q39.sourceRows,
  EndpointExclusion.Q40.sourceRows,
  EndpointExclusion.Q41.sourceRows,
  EndpointExclusion.Q42.sourceRows,
  EndpointExclusion.Q43.sourceRows,
  EndpointExclusion.Q44.sourceRows,
  EndpointExclusion.Q45.sourceRows,
  EndpointExclusion.Q46.sourceRows,
  EndpointExclusion.Q47.sourceRows,
  EndpointExclusion.Q48.sourceRows,
  EndpointExclusion.Q49.sourceRows,
  EndpointExclusion.Q50.sourceRows,
  EndpointExclusion.Q51.sourceRows
]

theorem ordinary_rejected_actual {r : Rows} (h : r ∈ ordinaryRejectedRows) (ord : StrictOrder 13 r) :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1 := by
  simp only [ordinaryRejectedRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EndpointExclusion.Q00.excludes_profile
  · exact EndpointExclusion.Q01.excludes_profile
  · exact EndpointExclusion.Q02.excludes_profile
  · exact EndpointExclusion.Q03.excludes_profile
  · exact EndpointExclusion.Q04.excludes_profile
  · exact EndpointExclusion.Q05.excludes_profile
  · exact EndpointExclusion.Q06.excludes_profile
  · exact EndpointExclusion.Q07.excludes_profile
  · exact EndpointExclusion.Q08.excludes_profile
  · exact EndpointExclusion.Q09.excludes_profile
  · exact EndpointExclusion.Q10.excludes_profile
  · exact EndpointExclusion.Q11.excludes_profile
  · exact EndpointExclusion.Q12.excludes_profile
  · exact EndpointExclusion.Q13.excludes_profile
  · exact EndpointExclusion.Q14.excludes_profile
  · exact EndpointExclusion.Q15.excludes_profile
  · exact EndpointExclusion.Q16.excludes_profile
  · exact EndpointExclusion.Q17.excludes_profile
  · exact EndpointExclusion.Q18.excludes_profile
  · exact EndpointExclusion.Q19.excludes_profile
  · exact EndpointExclusion.Q20.excludes_profile
  · exact EndpointExclusion.Q21.excludes_profile
  · exact EndpointExclusion.Q22.excludes_profile
  · exact EndpointExclusion.Q23.excludes_profile
  · exact EndpointExclusion.Q24.excludes_profile
  · exact EndpointExclusion.Q25.excludes_profile
  · exact EndpointExclusion.Q26.excludes_profile
  · exact EndpointExclusion.Q27.excludes_profile
  · exact EndpointExclusion.Q28.excludes_profile
  · exact EndpointExclusion.Q29.excludes_profile
  · exact EndpointExclusion.Q30.excludes_profile
  · exact EndpointExclusion.Q31.excludes_profile
  · exact EndpointExclusion.Q32.excludes_profile
  · exact EndpointExclusion.Q33.excludes_profile
  · exact EndpointExclusion.Q34.excludes_profile
  · exact EndpointExclusion.Q35.excludes_profile
  · exact EndpointExclusion.Q36.excludes_profile
  · exact EndpointExclusion.Q37.excludes_profile
  · exact EndpointExclusion.Q38.excludes_profile
  · exact EndpointExclusion.Q39.excludes_profile
  · exact EndpointExclusion.Q40.excludes_profile
  · exact EndpointExclusion.Q41.excludes_profile
  · exact EndpointExclusion.Q42.excludes_profile
  · exact EndpointExclusion.Q43.excludes_profile
  · exact EndpointExclusion.Q44.excludes_profile
  · exact EndpointExclusion.Q45.excludes_profile
  · exact EndpointExclusion.Q46.excludes_profile
  · exact EndpointExclusion.Q47.excludes_profile
  · exact EndpointExclusion.Q48.excludes_profile
  · exact EndpointExclusion.Q49.excludes_profile
  · exact EndpointExclusion.Q50.excludes_profile
  · exact EndpointExclusion.Q51.excludes_profile

def ruledModels : List Rows :=
  oneBeatCatalogueRows ++ ordinaryRejectedRows ++ ThirteenShallowEightSeven.excludedRows

theorem realized_of_ruled_model {r : Rows} (h : r ∈ ruledModels) (ord : StrictOrder 13 r)
    (profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1) :
    r ∈ oneBeatCatalogueRows := by
  unfold ruledModels at h
  rcases List.mem_append.mp h with combined | negative
  · rcases List.mem_append.mp combined with positive | ordinary
    · exact positive
    · exact (ordinary_rejected_actual ordinary ord profile).elim
  · exact (ThirteenShallowEightSeven.excluded_rows_negative negative ord profile).elim

#print axioms realized_of_ruled_model

end ThirteenNoBeatLayout.OneBeatCore
