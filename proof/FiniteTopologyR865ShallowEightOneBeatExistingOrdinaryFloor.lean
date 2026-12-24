module

public import FiniteTopologyR865ShallowEightOneBeatExistingModelOrdinaryFloor
public import ThirteenOneBeatExactCatalogue
public import FiniteTopologyR865OrdinaryEightOneBeatScannedSource
public import ThirteenShallowEightSevenOrdinaryLower

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open FiniteTopology Topology FiniteTopology.WeakTwoBlockDrop
open ThirteenNoBeatLayout.OneBeatCore
open FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
open ThirteenShallowEightSeven (ordinary_lower_of_cycle_bank beatDeleteProfile )

set_option maxHeartbeats 0
set_option maxRecDepth 32000


private theorem model_floor_of_fixed_link {raw : Rows} {mark : Fin 12} {bank : List RouteWitness}
    (checked : bank.all RouteWitness.verified = true)
    (classified : bank.all (fun link => ruledModels.contains link.model) = true)
    (seen : ∃ entry ∈ bank, entry.mark = mark ∧ entry.raw = raw)
    (order : StrictOrder 13 raw) {b j : Nat}
    (actual : HasAtlasProfile (ofRows order mark.castSucc) 8 1 b j) : 5 ≤ b ∨ 1 < j := by
  obtain ⟨entry,written,rfl,rfl⟩ := seen
  have proof := List.all_eq_true.mp checked entry written
  obtain ⟨labelOrder,e,pin⟩ := entry.sound proof order
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp classified entry written)
  let L := ofRows labelOrder 12
  letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
  have profile := HasAtlasProfile.of_orderIso (M := ofRows order entry.mark.castSucc) (N := L) e pin actual
  exact one_beat_model_floor_or_target_deep listed labelOrder profile

private theorem model_floor_of_fixed_scan {r raw : Rows} {mark : Fin 12}
    (known : r ∈ checkedCores) (scanned : raw ∈ scannedMarkedRows r mark)
    (order : StrictOrder 13 raw) {b j : Nat}
    (actual : HasAtlasProfile (ofRows order mark.castSucc) 8 1 b j) : 5 ≤ b ∨ 1 < j := by
  simp only [checkedCores,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact model_floor_of_fixed_link AnchoredLinks.C00.checked AnchoredLinks.C00.has_disposition
      (observed_entry_has_route (AnchoredLinks.C00.written_covered mark) (AnchoredChecks.C00.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C01.checked AnchoredLinks.C01.has_disposition
      (observed_entry_has_route (AnchoredLinks.C01.written_covered mark) (AnchoredChecks.C01.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C02.checked AnchoredLinks.C02.has_disposition
      (observed_entry_has_route (AnchoredLinks.C02.written_covered mark) (AnchoredChecks.C02.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C03.checked AnchoredLinks.C03.has_disposition
      (observed_entry_has_route (AnchoredLinks.C03.written_covered mark) (AnchoredChecks.C03.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C04.checked AnchoredLinks.C04.has_disposition
      (observed_entry_has_route (AnchoredLinks.C04.written_covered mark) (AnchoredChecks.C04.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C05.checked AnchoredLinks.C05.has_disposition
      (observed_entry_has_route (AnchoredLinks.C05.written_covered mark) (AnchoredChecks.C05.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C06.checked AnchoredLinks.C06.has_disposition
      (observed_entry_has_route (AnchoredLinks.C06.written_covered mark) (AnchoredChecks.C06.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C07.checked AnchoredLinks.C07.has_disposition
      (observed_entry_has_route (AnchoredLinks.C07.written_covered mark) (AnchoredChecks.C07.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C08.checked AnchoredLinks.C08.has_disposition
      (observed_entry_has_route (AnchoredLinks.C08.written_covered mark) (AnchoredChecks.C08.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C09.checked AnchoredLinks.C09.has_disposition
      (observed_entry_has_route (AnchoredLinks.C09.written_covered mark) (AnchoredChecks.C09.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C10.checked AnchoredLinks.C10.has_disposition
      (observed_entry_has_route (AnchoredLinks.C10.written_covered mark) (AnchoredChecks.C10.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C11.checked AnchoredLinks.C11.has_disposition
      (observed_entry_has_route (AnchoredLinks.C11.written_covered mark) (AnchoredChecks.C11.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C12.checked AnchoredLinks.C12.has_disposition
      (observed_entry_has_route (AnchoredLinks.C12.written_covered mark) (AnchoredChecks.C12.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C13.checked AnchoredLinks.C13.has_disposition
      (observed_entry_has_route (AnchoredLinks.C13.written_covered mark) (AnchoredChecks.C13.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C14.checked AnchoredLinks.C14.has_disposition
      (observed_entry_has_route (AnchoredLinks.C14.written_covered mark) (AnchoredChecks.C14.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C15.checked AnchoredLinks.C15.has_disposition
      (observed_entry_has_route (AnchoredLinks.C15.written_covered mark) (AnchoredChecks.C15.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C17.checked AnchoredLinks.C17.has_disposition
      (observed_entry_has_route (AnchoredLinks.C17.written_covered mark) (AnchoredChecks.C17.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C18.checked AnchoredLinks.C18.has_disposition
      (observed_entry_has_route (AnchoredLinks.C18.written_covered mark) (AnchoredChecks.C18.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C19.checked AnchoredLinks.C19.has_disposition
      (observed_entry_has_route (AnchoredLinks.C19.written_covered mark) (AnchoredChecks.C19.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C20.checked AnchoredLinks.C20.has_disposition
      (observed_entry_has_route (AnchoredLinks.C20.written_covered mark) (AnchoredChecks.C20.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C21.checked AnchoredLinks.C21.has_disposition
      (observed_entry_has_route (AnchoredLinks.C21.written_covered mark) (AnchoredChecks.C21.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C22.checked AnchoredLinks.C22.has_disposition
      (observed_entry_has_route (AnchoredLinks.C22.written_covered mark) (AnchoredChecks.C22.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C23.checked AnchoredLinks.C23.has_disposition
      (observed_entry_has_route (AnchoredLinks.C23.written_covered mark) (AnchoredChecks.C23.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C24.checked AnchoredLinks.C24.has_disposition
      (observed_entry_has_route (AnchoredLinks.C24.written_covered mark) (AnchoredChecks.C24.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C25.checked AnchoredLinks.C25.has_disposition
      (observed_entry_has_route (AnchoredLinks.C25.written_covered mark) (AnchoredChecks.C25.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C26.checked AnchoredLinks.C26.has_disposition
      (observed_entry_has_route (AnchoredLinks.C26.written_covered mark) (AnchoredChecks.C26.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C27.checked AnchoredLinks.C27.has_disposition
      (observed_entry_has_route (AnchoredLinks.C27.written_covered mark) (AnchoredChecks.C27.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C28.checked AnchoredLinks.C28.has_disposition
      (observed_entry_has_route (AnchoredLinks.C28.written_covered mark) (AnchoredChecks.C28.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C29.checked AnchoredLinks.C29.has_disposition
      (observed_entry_has_route (AnchoredLinks.C29.written_covered mark) (AnchoredChecks.C29.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C30.checked AnchoredLinks.C30.has_disposition
      (observed_entry_has_route (AnchoredLinks.C30.written_covered mark) (AnchoredChecks.C30.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C31.checked AnchoredLinks.C31.has_disposition
      (observed_entry_has_route (AnchoredLinks.C31.written_covered mark) (AnchoredChecks.C31.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C33.checked AnchoredLinks.C33.has_disposition
      (observed_entry_has_route (AnchoredLinks.C33.written_covered mark) (AnchoredChecks.C33.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C34.checked AnchoredLinks.C34.has_disposition
      (observed_entry_has_route (AnchoredLinks.C34.written_covered mark) (AnchoredChecks.C34.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C35.checked AnchoredLinks.C35.has_disposition
      (observed_entry_has_route (AnchoredLinks.C35.written_covered mark) (AnchoredChecks.C35.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C36.checked AnchoredLinks.C36.has_disposition
      (observed_entry_has_route (AnchoredLinks.C36.written_covered mark) (AnchoredChecks.C36.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C39.checked AnchoredLinks.C39.has_disposition
      (observed_entry_has_route (AnchoredLinks.C39.written_covered mark) (AnchoredChecks.C39.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C40.checked AnchoredLinks.C40.has_disposition
      (observed_entry_has_route (AnchoredLinks.C40.written_covered mark) (AnchoredChecks.C40.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C41.checked AnchoredLinks.C41.has_disposition
      (observed_entry_has_route (AnchoredLinks.C41.written_covered mark) (AnchoredChecks.C41.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C42.checked AnchoredLinks.C42.has_disposition
      (observed_entry_has_route (AnchoredLinks.C42.written_covered mark) (AnchoredChecks.C42.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C43.checked AnchoredLinks.C43.has_disposition
      (observed_entry_has_route (AnchoredLinks.C43.written_covered mark) (AnchoredChecks.C43.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C44.checked AnchoredLinks.C44.has_disposition
      (observed_entry_has_route (AnchoredLinks.C44.written_covered mark) (AnchoredChecks.C44.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C45.checked AnchoredLinks.C45.has_disposition
      (observed_entry_has_route (AnchoredLinks.C45.written_covered mark) (AnchoredChecks.C45.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C46.checked AnchoredLinks.C46.has_disposition
      (observed_entry_has_route (AnchoredLinks.C46.written_covered mark) (AnchoredChecks.C46.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C47.checked AnchoredLinks.C47.has_disposition
      (observed_entry_has_route (AnchoredLinks.C47.written_covered mark) (AnchoredChecks.C47.admits mark scanned))
      order actual
  · exact model_floor_of_fixed_link AnchoredLinks.C48.checked AnchoredLinks.C48.has_disposition
      (observed_entry_has_route (AnchoredLinks.C48.written_covered mark) (AnchoredChecks.C48.admits mark scanned))
      order actual

theorem shallow_eight_one_beat_core_floor_or_target_deep (M : MarkedOrder.{0}) {b j : Nat}
    (size : Nat.card M.Point = 13) (drop : b < 8)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (one : BeatChainToNoBeat 1 M.Point) (actual : HasAtlasProfile M 8 1 b j) : 5 ≤ b ∨ 1 < j := by
  have nonbeat := nonbeat_mark_of_strict_ordinary_drop M drop actual
  obtain ⟨point,beat,core⟩ := (show ∃ point : M.Point, (UpBeat point ∨ DownBeat point) ∧
    NoBeat {z : M.Point // z ≠ point} from one)
  obtain ⟨raw,model,listed,shallow,mark,scanned,ord,labels,pin⟩ :=
    actual_one_beat_source_in_scan_any_target M size actual nonbeat irreducible point beat core
  let L := ofRows ord mark.castSucc
  letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
  have matched : labels.symm M.mark = L.mark := by
    rw [← pin]
    exact labels.symm_apply_apply (show CategoryOrder ord from mark.castSucc)
  have localProfile := HasAtlasProfile.of_orderIso (M := M) (N := L) labels.symm matched actual
  exact model_floor_of_fixed_scan (known_scanned_core listed shallow) scanned ord localProfile

#print axioms shallow_eight_one_beat_core_floor_or_target_deep

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
