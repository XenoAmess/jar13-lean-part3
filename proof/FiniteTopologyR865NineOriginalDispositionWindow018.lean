module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther064
public import FiniteTopologyR865NineOldTargetDeletion001
public import FiniteTopologyR865NineOldTargetOther065
public import FiniteTopologyR865NineOldTargetOther066
public import FiniteTopologyR865NineOldTargetOther067
public import FiniteTopologyR865NineOldTargetOther068
public import FiniteTopologyR865NineOldTargetOther069
public import FiniteTopologyR865NineOldTargetOther070
public import FiniteTopologyR865NineOldTargetOther071

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_432 : OriginalNineDispositionAt 432 := by
  intro r found
  have fixed : originalNineRows[432]? = some [384, 464, 480, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther064.length := by decide +kernel
  let e := oldOther064[0]'bound
  have included : e ∈ oldOther064 := List.getElem_mem (l := oldOther064) bound
  exact oldOther064_first_cover order e.2 included

theorem fixedOriginalNineDisposition_433 : OriginalNineDispositionAt 433 := by
  intro r found
  have fixed : originalNineRows[433]? = some [384, 464, 480, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther064.length := by decide +kernel
  let e := oldOther064[1]'bound
  have included : e ∈ oldOther064 := List.getElem_mem (l := oldOther064) bound
  exact oldOther064_first_cover order e.2 included

theorem fixedOriginalNineDisposition_434 : OriginalNineDispositionAt 434 := by
  intro r found
  have fixed : originalNineRows[434]? = some [384, 464, 480, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 13 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[13]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_435 : OriginalNineDispositionAt 435 := by
  intro r found
  have fixed : originalNineRows[435]? = some [384, 480, 480, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_436 : OriginalNineDispositionAt 436 := by
  intro r found
  have fixed : originalNineRows[436]? = some [384, 480, 480, 480, 480, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther065.length := by decide +kernel
  let e := oldOther065[0]'bound
  have included : e ∈ oldOther065 := List.getElem_mem (l := oldOther065) bound
  exact oldOther065_first_cover order e.2 included

theorem fixedOriginalNineDisposition_437 : OriginalNineDispositionAt 437 := by
  intro r found
  have fixed : originalNineRows[437]? = some [384, 480, 480, 480, 480, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 14 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[14]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_438 : OriginalNineDispositionAt 438 := by
  intro r found
  have fixed : originalNineRows[438]? = some [384, 480, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_439 : OriginalNineDispositionAt 439 := by
  intro r found
  have fixed : originalNineRows[439]? = some [384, 480, 496, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther065.length := by decide +kernel
  let e := oldOther065[1]'bound
  have included : e ∈ oldOther065 := List.getElem_mem (l := oldOther065) bound
  exact oldOther065_first_cover order e.2 included

theorem fixedOriginalNineDisposition_440 : OriginalNineDispositionAt 440 := by
  intro r found
  have fixed : originalNineRows[440]? = some [384, 480, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther066.length := by decide +kernel
  let e := oldOther066[0]'bound
  have included : e ∈ oldOther066 := List.getElem_mem (l := oldOther066) bound
  exact oldOther066_first_cover order e.2 included

theorem fixedOriginalNineDisposition_441 : OriginalNineDispositionAt 441 := by
  intro r found
  have fixed : originalNineRows[441]? = some [384, 480, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther066.length := by decide +kernel
  let e := oldOther066[1]'bound
  have included : e ∈ oldOther066 := List.getElem_mem (l := oldOther066) bound
  exact oldOther066_first_cover order e.2 included

theorem fixedOriginalNineDisposition_442 : OriginalNineDispositionAt 442 := by
  intro r found
  have fixed : originalNineRows[442]? = some [384, 480, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther067.length := by decide +kernel
  let e := oldOther067[0]'bound
  have included : e ∈ oldOther067 := List.getElem_mem (l := oldOther067) bound
  exact oldOther067_first_cover order e.2 included

theorem fixedOriginalNineDisposition_443 : OriginalNineDispositionAt 443 := by
  intro r found
  have fixed : originalNineRows[443]? = some [384, 480, 496, 496, 384, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther067.length := by decide +kernel
  let e := oldOther067[1]'bound
  have included : e ∈ oldOther067 := List.getElem_mem (l := oldOther067) bound
  exact oldOther067_first_cover order e.2 included

theorem fixedOriginalNineDisposition_444 : OriginalNineDispositionAt 444 := by
  intro r found
  have fixed : originalNineRows[444]? = some [384, 480, 496, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 15 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[15]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_445 : OriginalNineDispositionAt 445 := by
  intro r found
  have fixed : originalNineRows[445]? = some [384, 480, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther068.length := by decide +kernel
  let e := oldOther068[0]'bound
  have included : e ∈ oldOther068 := List.getElem_mem (l := oldOther068) bound
  exact oldOther068_first_cover order e.2 included

theorem fixedOriginalNineDisposition_446 : OriginalNineDispositionAt 446 := by
  intro r found
  have fixed : originalNineRows[446]? = some [384, 480, 496, 496, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther068.length := by decide +kernel
  let e := oldOther068[1]'bound
  have included : e ∈ oldOther068 := List.getElem_mem (l := oldOther068) bound
  exact oldOther068_first_cover order e.2 included

theorem fixedOriginalNineDisposition_447 : OriginalNineDispositionAt 447 := by
  intro r found
  have fixed : originalNineRows[447]? = some [384, 496, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_448 : OriginalNineDispositionAt 448 := by
  intro r found
  have fixed : originalNineRows[448]? = some [384, 496, 496, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther069.length := by decide +kernel
  let e := oldOther069[0]'bound
  have included : e ∈ oldOther069 := List.getElem_mem (l := oldOther069) bound
  exact oldOther069_first_cover order e.2 included

theorem fixedOriginalNineDisposition_449 : OriginalNineDispositionAt 449 := by
  intro r found
  have fixed : originalNineRows[449]? = some [384, 496, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther069.length := by decide +kernel
  let e := oldOther069[1]'bound
  have included : e ∈ oldOther069 := List.getElem_mem (l := oldOther069) bound
  exact oldOther069_first_cover order e.2 included

theorem fixedOriginalNineDisposition_450 : OriginalNineDispositionAt 450 := by
  intro r found
  have fixed : originalNineRows[450]? = some [384, 496, 496, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 16 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[16]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_451 : OriginalNineDispositionAt 451 := by
  intro r found
  have fixed : originalNineRows[451]? = some [384, 496, 496, 496, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther070.length := by decide +kernel
  let e := oldOther070[0]'bound
  have included : e ∈ oldOther070 := List.getElem_mem (l := oldOther070) bound
  exact oldOther070_first_cover order e.2 included

theorem fixedOriginalNineDisposition_452 : OriginalNineDispositionAt 452 := by
  intro r found
  have fixed : originalNineRows[452]? = some [384, 504, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_453 : OriginalNineDispositionAt 453 := by
  intro r found
  have fixed : originalNineRows[453]? = some [384, 504, 504, 0, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther070.length := by decide +kernel
  let e := oldOther070[1]'bound
  have included : e ∈ oldOther070 := List.getElem_mem (l := oldOther070) bound
  exact oldOther070_first_cover order e.2 included

theorem fixedOriginalNineDisposition_454 : OriginalNineDispositionAt 454 := by
  intro r found
  have fixed : originalNineRows[454]? = some [384, 504, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther071.length := by decide +kernel
  let e := oldOther071[0]'bound
  have included : e ∈ oldOther071 := List.getElem_mem (l := oldOther071) bound
  exact oldOther071_first_cover order e.2 included

theorem fixedOriginalNineDisposition_455 : OriginalNineDispositionAt 455 := by
  intro r found
  have fixed : originalNineRows[455]? = some [384, 504, 504, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther071.length := by decide +kernel
  let e := oldOther071[1]'bound
  have included : e ∈ oldOther071 := List.getElem_mem (l := oldOther071) bound
  exact oldOther071_first_cover order e.2 included

theorem originalNineDispositions_window018 (i : Nat) (inside : i ∈ List.range' 432 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 432 ∨ i = 433 ∨ i = 434 ∨ i = 435 ∨ i = 436 ∨ i = 437 ∨ i = 438 ∨ i = 439 ∨ i = 440 ∨ i = 441 ∨ i = 442 ∨ i = 443 ∨ i = 444 ∨ i = 445 ∨ i = 446 ∨ i = 447 ∨ i = 448 ∨ i = 449 ∨ i = 450 ∨ i = 451 ∨ i = 452 ∨ i = 453 ∨ i = 454 ∨ i = 455 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_432
  · exact fixedOriginalNineDisposition_433
  · exact fixedOriginalNineDisposition_434
  · exact fixedOriginalNineDisposition_435
  · exact fixedOriginalNineDisposition_436
  · exact fixedOriginalNineDisposition_437
  · exact fixedOriginalNineDisposition_438
  · exact fixedOriginalNineDisposition_439
  · exact fixedOriginalNineDisposition_440
  · exact fixedOriginalNineDisposition_441
  · exact fixedOriginalNineDisposition_442
  · exact fixedOriginalNineDisposition_443
  · exact fixedOriginalNineDisposition_444
  · exact fixedOriginalNineDisposition_445
  · exact fixedOriginalNineDisposition_446
  · exact fixedOriginalNineDisposition_447
  · exact fixedOriginalNineDisposition_448
  · exact fixedOriginalNineDisposition_449
  · exact fixedOriginalNineDisposition_450
  · exact fixedOriginalNineDisposition_451
  · exact fixedOriginalNineDisposition_452
  · exact fixedOriginalNineDisposition_453
  · exact fixedOriginalNineDisposition_454
  · exact fixedOriginalNineDisposition_455

#print axioms originalNineDispositions_window018

end FiniteTopology.R865SortedCorePrefix
