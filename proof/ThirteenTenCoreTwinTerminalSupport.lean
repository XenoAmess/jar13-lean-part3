module

public import ThirteenTenCoreIntermediateActual
public import ThirteenTenCoreFinalSupport
public import ThirteenTwinCanonicalActual

@[expose] public section

namespace ThirteenTenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

theorem actual_eight_seven_threeBeat_source_in_catalogue_of_twin_routes
    (certified : ∀ {old raw : Rows} {mark : Fin 12}, old ∈ Intermediate.models →
      raw ∈ prunedMarkedRows old mark → twinCanonicalRow old mark raw → Disposition mark raw)
    (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (third : {z : {z : M.Point // z ≠ first} // z ≠ second}) (lastBeat : UpBeat third ∨ DownBeat third)
    (core : NoBeat {z : {z : {z : M.Point // z ≠ first} // z ≠ second} // z ≠ third}) :
    ∃ r ∈ catalogueRows, ∃ ord : StrictOrder 13 r, ∃ labels : CategoryOrder ord ≃o M.Point,
      labels (show CategoryOrder ord from (12 : Fin 13)) = M.mark := by
  classical
  obtain ⟨old,known,mark,raw,scanned,ord,labels,pin,lastLabel⟩ :=
    Intermediate.actual_eight_seven_threeBeat_source_in_pruned_scans M size profile irreducible first beat second again third lastBeat core
  obtain ⟨tidy,tidyScan,canonical,tidyOrder,tidyLabels,tidyPin⟩ :=
    normalize_actual_pruned_route M profile irreducible scanned ord labels pin first lastLabel beat
  let ord := tidyOrder
  let labels := tidyLabels
  have pin := tidyPin
  let L := MarkedOrder.ofRows ord mark.castSucc
  letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
  have matched : labels.symm M.mark = L.mark := by
    rw [← pin]
    exact labels.symm_apply_apply (show CategoryOrder ord from mark.castSucc)
  have localProfile := MarkedOrder.HasAtlasProfile.of_orderIso (M := M) (N := L) labels.symm matched profile
  obtain ⟨r,present,rep,rowIso,agrees⟩ := certified known tidyScan canonical ord localProfile
  refine ⟨r,present,rep,rowIso.symm.trans labels,?_⟩
  have recover := (congrArg rowIso.symm agrees.symm).trans (rowIso.symm_apply_apply
    (show CategoryOrder ord from mark.castSucc))
  exact (congrArg labels recover).trans pin

#print axioms actual_eight_seven_threeBeat_source_in_catalogue_of_twin_routes

end ThirteenTenCore.FinalRoutes
