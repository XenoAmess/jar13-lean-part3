module

public import ThirteenOneBeatRouteWitness
public import ThirteenBeatAnchorBitScan
public import ThirteenTenCoreEndpointExclude00
public import ThirteenTenCoreEndpointExclude01
public import ThirteenTenCoreEndpointExclude02
public import ThirteenTenCoreEndpointExclude03
public import ThirteenTenCoreEndpointExclude04
public import ThirteenTenCoreEndpointExclude05
public import ThirteenTenCoreEndpointExclude06

@[expose] public section

namespace ThirteenTenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def catalogueRows : List Rows := [
[1028, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2040, 4093],
  [1052, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 2028, 4093],
  [1084, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 2012, 4093],
  [1148, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 1980, 4093],
  [1276, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 124, 1916, 4093],
  [1532, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 252, 1788, 4093],
  [5116, 7160, 4096, 0, 0, 0, 0, 0, 0, 0, 6148, 4096, 0],
  [5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],
  [6012, 5116, 0, 0, 0, 0, 0, 4096, 0, 0, 4220, 5372, 0],
  [6076, 5116, 0, 0, 0, 0, 4096, 0, 0, 0, 4156, 5244, 0],
  [6108, 5116, 0, 0, 0, 4096, 0, 0, 0, 0, 4124, 5180, 0],
  [6124, 5116, 0, 0, 4096, 0, 0, 0, 0, 0, 4108, 5148, 0],
  [6132, 5116, 0, 4096, 0, 0, 0, 0, 0, 0, 4100, 5132, 0]
]

theorem catalogue_count : catalogueRows.length = 13 := rfl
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
  EndpointExclusion.Q19.sourceRows
]

theorem rejected_actual {r : Rows} (h : r ∈ rejected) (ord : StrictOrder 13 r) :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1 := by
  simp only [rejected,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end ThirteenTenCore.FinalRoutes
