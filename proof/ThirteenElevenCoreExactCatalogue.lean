module

public import ThirteenElevenCoreTerminalSupport
public import ThirteenElevenCoreRealizedCatalogue
public import ThirteenElevenCoreFinalFastScan000
public import ThirteenElevenCoreFinalFastScan001
public import ThirteenElevenCoreFinalFastScan002
public import ThirteenElevenCoreFinalFastScan003
public import ThirteenElevenCoreFinalFastScan004
public import ThirteenElevenCoreFinalFastScan005
public import ThirteenElevenCoreFinalFastScan006
public import ThirteenElevenCoreFinalFastScan007
public import ThirteenElevenCoreFinalFastScan008
public import ThirteenElevenCoreFinalFastScan009
public import ThirteenElevenCoreFinalFastScan010
public import ThirteenElevenCoreFinalFastScan011
public import ThirteenElevenCoreFinalFastScan012
public import ThirteenElevenCoreFinalFastScan013
public import ThirteenElevenCoreFinalFastScan014
public import ThirteenElevenCoreFinalFastScan015
public import ThirteenElevenCoreFinalFastScan016
public import ThirteenElevenCoreFinalFastScan017
public import ThirteenElevenCoreFinalFastScan018
public import ThirteenElevenCoreFinalFastScan019
public import ThirteenElevenCoreFinalFastScan020
public import ThirteenElevenCoreFinalFastScan021
public import ThirteenElevenCoreFinalFastScan022
public import ThirteenElevenCoreFinalFastScan023
public import ThirteenElevenCoreFinalFastScan024
public import ThirteenElevenCoreFinalFastScan025
public import ThirteenElevenCoreFinalFastScan026
public import ThirteenElevenCoreFinalFastScan027
public import ThirteenElevenCoreFinalFastScan028
public import ThirteenElevenCoreFinalFastScan029
public import ThirteenElevenCoreFinalFastScan030
public import ThirteenElevenCoreFinalFastScan031
public import ThirteenElevenCoreFinalFastScan032
public import ThirteenElevenCoreFinalFastScan033
public import ThirteenElevenCoreFinalFastScan034
public import ThirteenElevenCoreFinalFastScan035
public import ThirteenElevenCoreFinalFastScan036
public import ThirteenElevenCoreFinalFastScan037
public import ThirteenElevenCoreFinalFastScan038
public import ThirteenElevenCoreFinalFastScan039
public import ThirteenElevenCoreFinalFastScan040
public import ThirteenElevenCoreFinalFastScan041
public import ThirteenElevenCoreFinalFastScan042
public import ThirteenElevenCoreFinalFastScan043
public import ThirteenElevenCoreFinalFastScan044
public import ThirteenElevenCoreFinalFastScan045
public import ThirteenElevenCoreFinalFastScan046
public import ThirteenElevenCoreFinalFastScan047
public import ThirteenElevenCoreFinalFastScan048
public import ThirteenElevenCoreFinalFastScan049

@[expose] public section

namespace ThirteenElevenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 42000

def checkedModels : List Rows := [
Prepared.C000.base,
  Prepared.C001.base,
  Prepared.C002.base,
  Prepared.C003.base,
  Prepared.C004.base,
  Prepared.C005.base,
  Prepared.C006.base,
  Prepared.C007.base,
  Prepared.C008.base,
  Prepared.C009.base,
  Prepared.C010.base,
  Prepared.C011.base,
  Prepared.C012.base,
  Prepared.C013.base,
  Prepared.C014.base,
  Prepared.C015.base,
  Prepared.C016.base,
  Prepared.C017.base,
  Prepared.C018.base,
  Prepared.C019.base,
  Prepared.C020.base,
  Prepared.C021.base,
  Prepared.C022.base,
  Prepared.C023.base,
  Prepared.C024.base,
  Prepared.C025.base,
  Prepared.C026.base,
  Prepared.C027.base,
  Prepared.C028.base,
  Prepared.C029.base,
  Prepared.C030.base,
  Prepared.C031.base,
  Prepared.C032.base,
  Prepared.C033.base,
  Prepared.C034.base,
  Prepared.C035.base,
  Prepared.C036.base,
  Prepared.C037.base,
  Prepared.C038.base,
  Prepared.C039.base,
  Prepared.C040.base,
  Prepared.C041.base,
  Prepared.C042.base,
  Prepared.C043.base,
  Prepared.C044.base,
  Prepared.C045.base,
  Prepared.C046.base,
  Prepared.C047.base,
  Prepared.C048.base,
  Prepared.C049.base,
  Prepared.C050.base,
  Prepared.C051.base,
  Prepared.C052.base,
  Prepared.C053.base,
  Prepared.C054.base,
  Prepared.C055.base,
  Prepared.C056.base,
  Prepared.C057.base,
  Prepared.C058.base,
  Prepared.C059.base,
  Prepared.C060.base,
  Prepared.C061.base,
  Prepared.C062.base,
  Prepared.C063.base,
  Prepared.C064.base,
  Prepared.C065.base,
  Prepared.C066.base,
  Prepared.C067.base,
  Prepared.C068.base,
  Prepared.C069.base,
  Prepared.C070.base,
  Prepared.C071.base,
  Prepared.C072.base,
  Prepared.C073.base,
  Prepared.C074.base,
  Prepared.C075.base,
  Prepared.C076.base,
  Prepared.C077.base,
  Prepared.C078.base,
  Prepared.C079.base,
  Prepared.C080.base,
  Prepared.C081.base,
  Prepared.C082.base,
  Prepared.C083.base,
  Prepared.C084.base,
  Prepared.C085.base,
  Prepared.C086.base,
  Prepared.C087.base,
  Prepared.C088.base,
  Prepared.C089.base,
  Prepared.C090.base,
  Prepared.C091.base,
  Prepared.C092.base,
  Prepared.C093.base,
  Prepared.C094.base,
  Prepared.C095.base,
  Prepared.C096.base,
  Prepared.C097.base,
  Prepared.C098.base,
  Prepared.C099.base
]
theorem same_models : checkedModels = Intermediate.models := by decide +kernel

theorem known_case {old raw : Rows} {mark : Fin 12} (model : old ∈ Intermediate.models)
    (scanned : raw ∈ prunedMarkedRows old mark) : Disposition mark raw := by
  rw [← same_models] at model
  simp only [checkedModels,List.mem_cons,List.not_mem_nil,or_false] at model
  rcases model with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Prepared.C000.exact_scan scanned
  · exact Prepared.C001.exact_scan scanned
  · exact Prepared.C002.exact_scan scanned
  · exact Prepared.C003.exact_scan scanned
  · exact Prepared.C004.exact_scan scanned
  · exact Prepared.C005.exact_scan scanned
  · exact Prepared.C006.exact_scan scanned
  · exact Prepared.C007.exact_scan scanned
  · exact Prepared.C008.exact_scan scanned
  · exact Prepared.C009.exact_scan scanned
  · exact Prepared.C010.exact_scan scanned
  · exact Prepared.C011.exact_scan scanned
  · exact Prepared.C012.exact_scan scanned
  · exact Prepared.C013.exact_scan scanned
  · exact Prepared.C014.exact_scan scanned
  · exact Prepared.C015.exact_scan scanned
  · exact Prepared.C016.exact_scan scanned
  · exact Prepared.C017.exact_scan scanned
  · exact Prepared.C018.exact_scan scanned
  · exact Prepared.C019.exact_scan scanned
  · exact Prepared.C020.exact_scan scanned
  · exact Prepared.C021.exact_scan scanned
  · exact Prepared.C022.exact_scan scanned
  · exact Prepared.C023.exact_scan scanned
  · exact Prepared.C024.exact_scan scanned
  · exact Prepared.C025.exact_scan scanned
  · exact Prepared.C026.exact_scan scanned
  · exact Prepared.C027.exact_scan scanned
  · exact Prepared.C028.exact_scan scanned
  · exact Prepared.C029.exact_scan scanned
  · exact Prepared.C030.exact_scan scanned
  · exact Prepared.C031.exact_scan scanned
  · exact Prepared.C032.exact_scan scanned
  · exact Prepared.C033.exact_scan scanned
  · exact Prepared.C034.exact_scan scanned
  · exact Prepared.C035.exact_scan scanned
  · exact Prepared.C036.exact_scan scanned
  · exact Prepared.C037.exact_scan scanned
  · exact Prepared.C038.exact_scan scanned
  · exact Prepared.C039.exact_scan scanned
  · exact Prepared.C040.exact_scan scanned
  · exact Prepared.C041.exact_scan scanned
  · exact Prepared.C042.exact_scan scanned
  · exact Prepared.C043.exact_scan scanned
  · exact Prepared.C044.exact_scan scanned
  · exact Prepared.C045.exact_scan scanned
  · exact Prepared.C046.exact_scan scanned
  · exact Prepared.C047.exact_scan scanned
  · exact Prepared.C048.exact_scan scanned
  · exact Prepared.C049.exact_scan scanned
  · exact Prepared.C050.exact_scan scanned
  · exact Prepared.C051.exact_scan scanned
  · exact Prepared.C052.exact_scan scanned
  · exact Prepared.C053.exact_scan scanned
  · exact Prepared.C054.exact_scan scanned
  · exact Prepared.C055.exact_scan scanned
  · exact Prepared.C056.exact_scan scanned
  · exact Prepared.C057.exact_scan scanned
  · exact Prepared.C058.exact_scan scanned
  · exact Prepared.C059.exact_scan scanned
  · exact Prepared.C060.exact_scan scanned
  · exact Prepared.C061.exact_scan scanned
  · exact Prepared.C062.exact_scan scanned
  · exact Prepared.C063.exact_scan scanned
  · exact Prepared.C064.exact_scan scanned
  · exact Prepared.C065.exact_scan scanned
  · exact Prepared.C066.exact_scan scanned
  · exact Prepared.C067.exact_scan scanned
  · exact Prepared.C068.exact_scan scanned
  · exact Prepared.C069.exact_scan scanned
  · exact Prepared.C070.exact_scan scanned
  · exact Prepared.C071.exact_scan scanned
  · exact Prepared.C072.exact_scan scanned
  · exact Prepared.C073.exact_scan scanned
  · exact Prepared.C074.exact_scan scanned
  · exact Prepared.C075.exact_scan scanned
  · exact Prepared.C076.exact_scan scanned
  · exact Prepared.C077.exact_scan scanned
  · exact Prepared.C078.exact_scan scanned
  · exact Prepared.C079.exact_scan scanned
  · exact Prepared.C080.exact_scan scanned
  · exact Prepared.C081.exact_scan scanned
  · exact Prepared.C082.exact_scan scanned
  · exact Prepared.C083.exact_scan scanned
  · exact Prepared.C084.exact_scan scanned
  · exact Prepared.C085.exact_scan scanned
  · exact Prepared.C086.exact_scan scanned
  · exact Prepared.C087.exact_scan scanned
  · exact Prepared.C088.exact_scan scanned
  · exact Prepared.C089.exact_scan scanned
  · exact Prepared.C090.exact_scan scanned
  · exact Prepared.C091.exact_scan scanned
  · exact Prepared.C092.exact_scan scanned
  · exact Prepared.C093.exact_scan scanned
  · exact Prepared.C094.exact_scan scanned
  · exact Prepared.C095.exact_scan scanned
  · exact Prepared.C096.exact_scan scanned
  · exact Prepared.C097.exact_scan scanned
  · exact Prepared.C098.exact_scan scanned
  · exact Prepared.C099.exact_scan scanned

theorem actual_eight_seven_twoBeat_source_in_catalogue (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (core : NoBeat {z : {z : M.Point // z ≠ first} // z ≠ second}) :
    ∃ r ∈ catalogueRows, ∃ ord : StrictOrder 13 r, ∃ labels : CategoryOrder ord ≃o M.Point,
      labels (show CategoryOrder ord from (12 : Fin 13)) = M.mark :=
  actual_eight_seven_twoBeat_source_in_catalogue_of_routes known_case M size profile irreducible first beat second again core

theorem exact_profile_and_deletion_grade (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13)
    (irred : NoSameColorBeat (fun z : M.Point => z = M.mark)) :
    (MarkedOrder.HasAtlasProfile M 8 1 7 1 ∧ BeatChainToNoBeat 2 M.Point) ↔
    ∃ r ∈ catalogueRows, ∃ ord : StrictOrder 13 r, ∃ labels : CategoryOrder ord ≃o M.Point,
      labels (show CategoryOrder ord from (12 : Fin 13)) = M.mark := by
  constructor
  · rintro ⟨profile,chain⟩
    obtain ⟨first,beat,second,again,core⟩ := chain
    exact actual_eight_seven_twoBeat_source_in_catalogue M size profile irred first beat second again core
  · rintro ⟨row,listed,ord,iso,pin⟩
    obtain ⟨actualOrder,profile,_,chain⟩ := each_row_realized listed
    letI : Finite M.Point := Finite.of_injective iso.symm iso.symm.injective
    let L := MarkedOrder.ofRows ord 12
    have transported := MarkedOrder.HasAtlasProfile.of_orderIso (M := L) (N := M) iso pin profile
    exact ⟨transported,beatChain_orderIso iso chain⟩

#print axioms exact_profile_and_deletion_grade
#print axioms actual_eight_seven_twoBeat_source_in_catalogue

end ThirteenElevenCore.FinalRoutes
