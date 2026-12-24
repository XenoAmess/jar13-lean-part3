module

public import ThirteenOneBeatScannedActual
public import ThirteenOneBeatMarkedLinks00
public import ThirteenOneBeatMarkedLinks01
public import ThirteenOneBeatMarkedLinks02
public import ThirteenOneBeatMarkedLinks03
public import ThirteenOneBeatMarkedLinks04
public import ThirteenOneBeatMarkedLinks05
public import ThirteenOneBeatMarkedLinks06
public import ThirteenOneBeatMarkedLinks07
public import ThirteenOneBeatMarkedLinks08
public import ThirteenOneBeatMarkedLinks09
public import ThirteenOneBeatMarkedLinks10
public import ThirteenOneBeatMarkedLinks11
public import ThirteenOneBeatMarkedLinks12
public import ThirteenOneBeatMarkedLinks13
public import ThirteenOneBeatMarkedLinks14

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def checkedCores : List Rows := [
AnchoredChecks.C00.core,
  AnchoredChecks.C01.core,
  AnchoredChecks.C02.core,
  AnchoredChecks.C03.core,
  AnchoredChecks.C04.core,
  AnchoredChecks.C05.core,
  AnchoredChecks.C06.core,
  AnchoredChecks.C07.core,
  AnchoredChecks.C08.core,
  AnchoredChecks.C09.core,
  AnchoredChecks.C10.core,
  AnchoredChecks.C11.core,
  AnchoredChecks.C12.core,
  AnchoredChecks.C13.core,
  AnchoredChecks.C14.core,
  AnchoredChecks.C15.core,
  AnchoredChecks.C17.core,
  AnchoredChecks.C18.core,
  AnchoredChecks.C19.core,
  AnchoredChecks.C20.core,
  AnchoredChecks.C21.core,
  AnchoredChecks.C22.core,
  AnchoredChecks.C23.core,
  AnchoredChecks.C24.core,
  AnchoredChecks.C25.core,
  AnchoredChecks.C26.core,
  AnchoredChecks.C27.core,
  AnchoredChecks.C28.core,
  AnchoredChecks.C29.core,
  AnchoredChecks.C30.core,
  AnchoredChecks.C31.core,
  AnchoredChecks.C33.core,
  AnchoredChecks.C34.core,
  AnchoredChecks.C35.core,
  AnchoredChecks.C36.core,
  AnchoredChecks.C39.core,
  AnchoredChecks.C40.core,
  AnchoredChecks.C41.core,
  AnchoredChecks.C42.core,
  AnchoredChecks.C43.core,
  AnchoredChecks.C44.core,
  AnchoredChecks.C45.core,
  AnchoredChecks.C46.core,
  AnchoredChecks.C47.core,
  AnchoredChecks.C48.core
]

theorem known_scanned_core {r : Rows} (present : r ∈ Quotient.canonicalCores) (shallow : r ∉ deepCoreRows) :
    r ∈ checkedCores := by
  have same : Quotient.canonicalCores.filter (fun row => !deepCoreRows.contains row) = checkedCores := by decide +kernel
  rw [← same]
  exact List.mem_filter.mpr ⟨present, by simpa using shallow⟩

theorem every_actual_scanned_row_has_catalogue_model {r raw : Rows} {mark : Fin 12}
    (checked : r ∈ checkedCores) (scan : raw ∈ scannedMarkedRows r mark) : RouteBankOutcome mark raw := by
  simp only [checkedCores,List.mem_cons,List.not_mem_nil,or_false] at checked
  rcases checked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact AnchoredLinks.C00.covered scan
  · exact AnchoredLinks.C01.covered scan
  · exact AnchoredLinks.C02.covered scan
  · exact AnchoredLinks.C03.covered scan
  · exact AnchoredLinks.C04.covered scan
  · exact AnchoredLinks.C05.covered scan
  · exact AnchoredLinks.C06.covered scan
  · exact AnchoredLinks.C07.covered scan
  · exact AnchoredLinks.C08.covered scan
  · exact AnchoredLinks.C09.covered scan
  · exact AnchoredLinks.C10.covered scan
  · exact AnchoredLinks.C11.covered scan
  · exact AnchoredLinks.C12.covered scan
  · exact AnchoredLinks.C13.covered scan
  · exact AnchoredLinks.C14.covered scan
  · exact AnchoredLinks.C15.covered scan
  · exact AnchoredLinks.C17.covered scan
  · exact AnchoredLinks.C18.covered scan
  · exact AnchoredLinks.C19.covered scan
  · exact AnchoredLinks.C20.covered scan
  · exact AnchoredLinks.C21.covered scan
  · exact AnchoredLinks.C22.covered scan
  · exact AnchoredLinks.C23.covered scan
  · exact AnchoredLinks.C24.covered scan
  · exact AnchoredLinks.C25.covered scan
  · exact AnchoredLinks.C26.covered scan
  · exact AnchoredLinks.C27.covered scan
  · exact AnchoredLinks.C28.covered scan
  · exact AnchoredLinks.C29.covered scan
  · exact AnchoredLinks.C30.covered scan
  · exact AnchoredLinks.C31.covered scan
  · exact AnchoredLinks.C33.covered scan
  · exact AnchoredLinks.C34.covered scan
  · exact AnchoredLinks.C35.covered scan
  · exact AnchoredLinks.C36.covered scan
  · exact AnchoredLinks.C39.covered scan
  · exact AnchoredLinks.C40.covered scan
  · exact AnchoredLinks.C41.covered scan
  · exact AnchoredLinks.C42.covered scan
  · exact AnchoredLinks.C43.covered scan
  · exact AnchoredLinks.C44.covered scan
  · exact AnchoredLinks.C45.covered scan
  · exact AnchoredLinks.C46.covered scan
  · exact AnchoredLinks.C47.covered scan
  · exact AnchoredLinks.C48.covered scan

theorem actual_eight_seven_oneBeat_source_in_catalogue (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ r ∈ oneBeatCatalogueRows, ∃ ord : StrictOrder 13 r, ∃ labels : CategoryOrder ord ≃o M.Point,
      labels (show CategoryOrder ord from (12 : Fin 13)) = M.mark := by
  classical
  obtain ⟨raw,source,possible,shallow,mark,scanned,ord,labels,pin⟩ :=
    actual_eight_seven_oneBeat_source_in_scanned_marked_rows M size profile irreducible point beat core
  have known := known_scanned_core possible shallow
  let L := MarkedOrder.ofRows ord mark.castSucc
  letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
  have matched : labels.symm M.mark = L.mark := by
    rw [← pin]
    exact labels.symm_apply_apply (show CategoryOrder ord from mark.castSucc)
  have localProfile := MarkedOrder.HasAtlasProfile.of_orderIso (M := M) (N := L) labels.symm matched profile
  obtain ⟨r,present,rep,rowIso,agrees⟩ := every_actual_scanned_row_has_catalogue_model known scanned ord localProfile
  refine ⟨r,present,rep,rowIso.symm.trans labels,?_⟩
  have recover := (congrArg rowIso.symm agrees.symm).trans (rowIso.symm_apply_apply
    (show CategoryOrder ord from mark.castSucc))
  exact (congrArg labels recover).trans pin

#print axioms actual_eight_seven_oneBeat_source_in_catalogue

end ThirteenNoBeatLayout.OneBeatCore
