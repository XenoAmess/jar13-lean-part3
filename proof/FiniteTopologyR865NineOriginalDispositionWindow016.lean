module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther053
public import FiniteTopologyR865NineOldTargetDeletion001
public import FiniteTopologyR865NineOldTargetOther054
public import FiniteTopologyR865NineOldTargetOther055
public import FiniteTopologyR865NineOldTargetOther056

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_384 : OriginalNineDispositionAt 384 := by
  intro r found
  have fixed : originalNineRows[384]? = some [384, 384, 384, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_385 : OriginalNineDispositionAt 385 := by
  intro r found
  have fixed : originalNineRows[385]? = some [384, 384, 384, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_386 : OriginalNineDispositionAt 386 := by
  intro r found
  have fixed : originalNineRows[386]? = some [384, 384, 384, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_387 : OriginalNineDispositionAt 387 := by
  intro r found
  have fixed : originalNineRows[387]? = some [384, 384, 384, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_388 : OriginalNineDispositionAt 388 := by
  intro r found
  have fixed : originalNineRows[388]? = some [384, 384, 384, 480, 480, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther053.length := by decide +kernel
  let e := oldOther053[0]'bound
  have included : e ∈ oldOther053 := List.getElem_mem (l := oldOther053) bound
  exact oldOther053_first_cover order e.2 included

theorem fixedOriginalNineDisposition_389 : OriginalNineDispositionAt 389 := by
  intro r found
  have fixed : originalNineRows[389]? = some [384, 384, 384, 480, 480, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 7 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[7]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_390 : OriginalNineDispositionAt 390 := by
  intro r found
  have fixed : originalNineRows[390]? = some [384, 384, 416, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_391 : OriginalNineDispositionAt 391 := by
  intro r found
  have fixed : originalNineRows[391]? = some [384, 384, 448, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_392 : OriginalNineDispositionAt 392 := by
  intro r found
  have fixed : originalNineRows[392]? = some [384, 384, 448, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_393 : OriginalNineDispositionAt 393 := by
  intro r found
  have fixed : originalNineRows[393]? = some [384, 384, 448, 480, 480, 320, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther053.length := by decide +kernel
  let e := oldOther053[1]'bound
  have included : e ∈ oldOther053 := List.getElem_mem (l := oldOther053) bound
  exact oldOther053_first_cover order e.2 included

theorem fixedOriginalNineDisposition_394 : OriginalNineDispositionAt 394 := by
  intro r found
  have fixed : originalNineRows[394]? = some [384, 384, 448, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther054.length := by decide +kernel
  let e := oldOther054[0]'bound
  have included : e ∈ oldOther054 := List.getElem_mem (l := oldOther054) bound
  exact oldOther054_first_cover order e.2 included

theorem fixedOriginalNineDisposition_395 : OriginalNineDispositionAt 395 := by
  intro r found
  have fixed : originalNineRows[395]? = some [384, 384, 480, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_396 : OriginalNineDispositionAt 396 := by
  intro r found
  have fixed : originalNineRows[396]? = some [384, 384, 480, 480, 480, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther054.length := by decide +kernel
  let e := oldOther054[1]'bound
  have included : e ∈ oldOther054 := List.getElem_mem (l := oldOther054) bound
  exact oldOther054_first_cover order e.2 included

theorem fixedOriginalNineDisposition_397 : OriginalNineDispositionAt 397 := by
  intro r found
  have fixed : originalNineRows[397]? = some [384, 384, 480, 480, 480, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 8 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[8]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_398 : OriginalNineDispositionAt 398 := by
  intro r found
  have fixed : originalNineRows[398]? = some [384, 384, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_399 : OriginalNineDispositionAt 399 := by
  intro r found
  have fixed : originalNineRows[399]? = some [384, 384, 496, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther055.length := by decide +kernel
  let e := oldOther055[0]'bound
  have included : e ∈ oldOther055 := List.getElem_mem (l := oldOther055) bound
  exact oldOther055_first_cover order e.2 included

theorem fixedOriginalNineDisposition_400 : OriginalNineDispositionAt 400 := by
  intro r found
  have fixed : originalNineRows[400]? = some [384, 384, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther055.length := by decide +kernel
  let e := oldOther055[1]'bound
  have included : e ∈ oldOther055 := List.getElem_mem (l := oldOther055) bound
  exact oldOther055_first_cover order e.2 included

theorem fixedOriginalNineDisposition_401 : OriginalNineDispositionAt 401 := by
  intro r found
  have fixed : originalNineRows[401]? = some [384, 384, 496, 496, 192, 320, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 9 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[9]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_402 : OriginalNineDispositionAt 402 := by
  intro r found
  have fixed : originalNineRows[402]? = some [384, 384, 496, 496, 320, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 10 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[10]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_403 : OriginalNineDispositionAt 403 := by
  intro r found
  have fixed : originalNineRows[403]? = some [384, 384, 496, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 11 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[11]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_404 : OriginalNineDispositionAt 404 := by
  intro r found
  have fixed : originalNineRows[404]? = some [384, 384, 496, 496, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther056.length := by decide +kernel
  let e := oldOther056[0]'bound
  have included : e ∈ oldOther056 := List.getElem_mem (l := oldOther056) bound
  exact oldOther056_first_cover order e.2 included

theorem fixedOriginalNineDisposition_405 : OriginalNineDispositionAt 405 := by
  intro r found
  have fixed : originalNineRows[405]? = some [384, 400, 368, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_406 : OriginalNineDispositionAt 406 := by
  intro r found
  have fixed : originalNineRows[406]? = some [384, 400, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_407 : OriginalNineDispositionAt 407 := by
  intro r found
  have fixed : originalNineRows[407]? = some [384, 400, 480, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther056.length := by decide +kernel
  let e := oldOther056[1]'bound
  have included : e ∈ oldOther056 := List.getElem_mem (l := oldOther056) bound
  exact oldOther056_first_cover order e.2 included

theorem originalNineDispositions_window016 (i : Nat) (inside : i ∈ List.range' 384 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 384 ∨ i = 385 ∨ i = 386 ∨ i = 387 ∨ i = 388 ∨ i = 389 ∨ i = 390 ∨ i = 391 ∨ i = 392 ∨ i = 393 ∨ i = 394 ∨ i = 395 ∨ i = 396 ∨ i = 397 ∨ i = 398 ∨ i = 399 ∨ i = 400 ∨ i = 401 ∨ i = 402 ∨ i = 403 ∨ i = 404 ∨ i = 405 ∨ i = 406 ∨ i = 407 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_384
  · exact fixedOriginalNineDisposition_385
  · exact fixedOriginalNineDisposition_386
  · exact fixedOriginalNineDisposition_387
  · exact fixedOriginalNineDisposition_388
  · exact fixedOriginalNineDisposition_389
  · exact fixedOriginalNineDisposition_390
  · exact fixedOriginalNineDisposition_391
  · exact fixedOriginalNineDisposition_392
  · exact fixedOriginalNineDisposition_393
  · exact fixedOriginalNineDisposition_394
  · exact fixedOriginalNineDisposition_395
  · exact fixedOriginalNineDisposition_396
  · exact fixedOriginalNineDisposition_397
  · exact fixedOriginalNineDisposition_398
  · exact fixedOriginalNineDisposition_399
  · exact fixedOriginalNineDisposition_400
  · exact fixedOriginalNineDisposition_401
  · exact fixedOriginalNineDisposition_402
  · exact fixedOriginalNineDisposition_403
  · exact fixedOriginalNineDisposition_404
  · exact fixedOriginalNineDisposition_405
  · exact fixedOriginalNineDisposition_406
  · exact fixedOriginalNineDisposition_407

#print axioms originalNineDispositions_window016

end FiniteTopology.R865SortedCorePrefix
