module

public import ThirteenOneBeatRouteWitness
public import ThirteenBeatAnchorBitScan
public import ThirteenElevenCoreEndpointExclude00
public import ThirteenElevenCoreEndpointExclude01
public import ThirteenElevenCoreEndpointExclude02
public import ThirteenElevenCoreEndpointExclude03
public import ThirteenElevenCoreEndpointExclude04
public import ThirteenElevenCoreEndpointExclude05
public import ThirteenElevenCoreEndpointExclude06
public import ThirteenElevenCoreEndpointExclude07
public import ThirteenElevenCoreEndpointExclude08
public import ThirteenElevenCoreEndpointExclude09
public import ThirteenElevenCoreEndpointExclude10
public import ThirteenElevenCoreEndpointExclude11
public import ThirteenElevenCoreEndpointExclude12
public import ThirteenElevenCoreEndpointExclude13

@[expose] public section

namespace ThirteenElevenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def catalogueRows : List Rows := [
[24, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089],
  [24, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089],
  [24, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089],
  [40, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2008, 4089],
  [40, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2032, 4089],
  [72, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1976, 4089],
  [72, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 2032, 4089],
  [96, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 1976, 4089],
  [136, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1912, 4089],
  [136, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 2032, 4089],
  [192, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1912, 4089],
  [384, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1784, 4089],
  [6136, 8120, 6264, 0, 0, 0, 4096, 0, 0, 0, 0, 4096, 0],
  [6136, 8152, 6200, 0, 0, 4096, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8168, 6168, 0, 4096, 0, 0, 0, 0, 0, 0, 4096, 0]
]

theorem catalogue_count : catalogueRows.length = 15 := rfl
theorem catalogue_sublist : catalogueRows.Sublist ThirteenShallowEightSeven.realizedRows := by decide +kernel

def rejected : List Rows := [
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
  EndpointExclusion.Q41.sourceRows
]

theorem rejected_actual {r : Rows} (h : r ∈ rejected) (ord : StrictOrder 13 r) :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1 := by
  simp only [rejected,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

def models : List Rows := catalogueRows ++ rejected

theorem catalogue_of_model {r : Rows} (h : r ∈ models) (ord : StrictOrder 13 r)
    (profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1) :
    r ∈ catalogueRows := by
  obtain found | forbidden := List.mem_append.mp h
  · exact found
  · exact (rejected_actual forbidden ord profile).elim

theorem catalogue_pairwise_nonisomorphic :
    catalogueRows.Pairwise (fun a b => ∀ (left : StrictOrder 13 a) (right : StrictOrder 13 b),
      ¬ ∃ e : CategoryOrder left ≃o CategoryOrder right,
        e (show CategoryOrder left from (12 : Fin 13)) = (show CategoryOrder right from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.realized_rows_pairwise_nonisomorphic.sublist catalogue_sublist

def Disposition (mark : Fin 12) (raw : Rows) : Prop :=
  ∀ ord : StrictOrder 13 raw,
    MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 7 1 →
    ∃ r ∈ catalogueRows, ∃ model : StrictOrder 13 r, ∃ e : CategoryOrder ord ≃o CategoryOrder model,
      e (show CategoryOrder ord from mark.castSucc) = (show CategoryOrder model from (12 : Fin 13))

theorem outcome {raw : Rows} {mark : Fin 12} {entries : List RouteWitness}
    (checked : entries.all RouteWitness.verified = true)
    (resolved : entries.all (fun entry => models.contains entry.model) = true)
    (seen : ∃ entry ∈ entries, entry.mark = mark ∧ entry.raw = raw) : Disposition mark raw := by
  obtain ⟨entry,listed,rfl,rfl⟩ := seen
  intro ord profile
  have verified := List.all_eq_true.mp checked entry listed
  have known := List.contains_iff_mem.mp (List.all_eq_true.mp resolved entry listed)
  obtain ⟨target,iso,markAgrees⟩ := entry.sound verified ord
  letI : Finite (MarkedOrder.ofRows target 12).Point := inferInstanceAs (Finite (Fin 13))
  have actual := MarkedOrder.HasAtlasProfile.of_orderIso
    (M := MarkedOrder.ofRows ord entry.mark.castSucc) (N := MarkedOrder.ofRows target 12) iso markAgrees profile
  exact ⟨entry.model,catalogue_of_model known target actual,target,iso,markAgrees⟩

#print axioms catalogue_count
#print axioms catalogue_pairwise_nonisomorphic
#print axioms outcome

end ThirteenElevenCore.FinalRoutes
