module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetDeletion001
public import FiniteTopologyR865NineOldTargetOther035
public import FiniteTopologyR865NineOldTargetOther036
public import FiniteTopologyR865NineOldTargetOther037
public import FiniteTopologyR865NineOldTargetOther038
public import FiniteTopologyR865NineOldTargetOther039
public import FiniteTopologyR865NineOldTargetOther040
public import FiniteTopologyR865NineOldTargetOther041
public import FiniteTopologyR865NineOldTargetOther042
public import FiniteTopologyR865NineOldTargetOther043
public import FiniteTopologyR865NineOldTargetOther044

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_312 : OriginalNineDispositionAt 312 := by
  intro r found
  have fixed : originalNineRows[312]? = some [320, 432, 464, 480, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 3 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[3]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_313 : OriginalNineDispositionAt 313 := by
  intro r found
  have fixed : originalNineRows[313]? = some [320, 448, 432, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_314 : OriginalNineDispositionAt 314 := by
  intro r found
  have fixed : originalNineRows[314]? = some [320, 448, 432, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther035.length := by decide +kernel
  let e := oldOther035[0]'bound
  have included : e ∈ oldOther035 := List.getElem_mem (l := oldOther035) bound
  exact oldOther035_first_cover order e.2 included

theorem fixedOriginalNineDisposition_315 : OriginalNineDispositionAt 315 := by
  intro r found
  have fixed : originalNineRows[315]? = some [320, 448, 432, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther035.length := by decide +kernel
  let e := oldOther035[1]'bound
  have included : e ∈ oldOther035 := List.getElem_mem (l := oldOther035) bound
  exact oldOther035_first_cover order e.2 included

theorem fixedOriginalNineDisposition_316 : OriginalNineDispositionAt 316 := by
  intro r found
  have fixed : originalNineRows[316]? = some [320, 448, 448, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther036.length := by decide +kernel
  let e := oldOther036[0]'bound
  have included : e ∈ oldOther036 := List.getElem_mem (l := oldOther036) bound
  exact oldOther036_first_cover order e.2 included

theorem fixedOriginalNineDisposition_317 : OriginalNineDispositionAt 317 := by
  intro r found
  have fixed : originalNineRows[317]? = some [320, 448, 480, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther036.length := by decide +kernel
  let e := oldOther036[1]'bound
  have included : e ∈ oldOther036 := List.getElem_mem (l := oldOther036) bound
  exact oldOther036_first_cover order e.2 included

theorem fixedOriginalNineDisposition_318 : OriginalNineDispositionAt 318 := by
  intro r found
  have fixed : originalNineRows[318]? = some [320, 448, 496, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther037.length := by decide +kernel
  let e := oldOther037[0]'bound
  have included : e ∈ oldOther037 := List.getElem_mem (l := oldOther037) bound
  exact oldOther037_first_cover order e.2 included

theorem fixedOriginalNineDisposition_319 : OriginalNineDispositionAt 319 := by
  intro r found
  have fixed : originalNineRows[319]? = some [320, 448, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther037.length := by decide +kernel
  let e := oldOther037[1]'bound
  have included : e ∈ oldOther037 := List.getElem_mem (l := oldOther037) bound
  exact oldOther037_first_cover order e.2 included

theorem fixedOriginalNineDisposition_320 : OriginalNineDispositionAt 320 := by
  intro r found
  have fixed : originalNineRows[320]? = some [320, 448, 496, 496, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther038.length := by decide +kernel
  let e := oldOther038[0]'bound
  have included : e ∈ oldOther038 := List.getElem_mem (l := oldOther038) bound
  exact oldOther038_first_cover order e.2 included

theorem fixedOriginalNineDisposition_321 : OriginalNineDispositionAt 321 := by
  intro r found
  have fixed : originalNineRows[321]? = some [320, 464, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther038.length := by decide +kernel
  let e := oldOther038[1]'bound
  have included : e ∈ oldOther038 := List.getElem_mem (l := oldOther038) bound
  exact oldOther038_first_cover order e.2 included

theorem fixedOriginalNineDisposition_322 : OriginalNineDispositionAt 322 := by
  intro r found
  have fixed : originalNineRows[322]? = some [320, 464, 480, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 4 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[4]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_323 : OriginalNineDispositionAt 323 := by
  intro r found
  have fixed : originalNineRows[323]? = some [320, 480, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther039.length := by decide +kernel
  let e := oldOther039[0]'bound
  have included : e ∈ oldOther039 := List.getElem_mem (l := oldOther039) bound
  exact oldOther039_first_cover order e.2 included

theorem fixedOriginalNineDisposition_324 : OriginalNineDispositionAt 324 := by
  intro r found
  have fixed : originalNineRows[324]? = some [320, 480, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther039.length := by decide +kernel
  let e := oldOther039[1]'bound
  have included : e ∈ oldOther039 := List.getElem_mem (l := oldOther039) bound
  exact oldOther039_first_cover order e.2 included

theorem fixedOriginalNineDisposition_325 : OriginalNineDispositionAt 325 := by
  intro r found
  have fixed : originalNineRows[325]? = some [320, 480, 496, 496, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther040.length := by decide +kernel
  let e := oldOther040[0]'bound
  have included : e ∈ oldOther040 := List.getElem_mem (l := oldOther040) bound
  exact oldOther040_first_cover order e.2 included

theorem fixedOriginalNineDisposition_326 : OriginalNineDispositionAt 326 := by
  intro r found
  have fixed : originalNineRows[326]? = some [320, 496, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther040.length := by decide +kernel
  let e := oldOther040[1]'bound
  have included : e ∈ oldOther040 := List.getElem_mem (l := oldOther040) bound
  exact oldOther040_first_cover order e.2 included

theorem fixedOriginalNineDisposition_327 : OriginalNineDispositionAt 327 := by
  intro r found
  have fixed : originalNineRows[327]? = some [320, 496, 496, 496, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 5 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[5]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_328 : OriginalNineDispositionAt 328 := by
  intro r found
  have fixed : originalNineRows[328]? = some [320, 504, 504, 0, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther041.length := by decide +kernel
  let e := oldOther041[0]'bound
  have included : e ∈ oldOther041 := List.getElem_mem (l := oldOther041) bound
  exact oldOther041_first_cover order e.2 included

theorem fixedOriginalNineDisposition_329 : OriginalNineDispositionAt 329 := by
  intro r found
  have fixed : originalNineRows[329]? = some [320, 504, 504, 0, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther041.length := by decide +kernel
  let e := oldOther041[1]'bound
  have included : e ∈ oldOther041 := List.getElem_mem (l := oldOther041) bound
  exact oldOther041_first_cover order e.2 included

theorem fixedOriginalNineDisposition_330 : OriginalNineDispositionAt 330 := by
  intro r found
  have fixed : originalNineRows[330]? = some [320, 504, 504, 320, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther042.length := by decide +kernel
  let e := oldOther042[0]'bound
  have included : e ∈ oldOther042 := List.getElem_mem (l := oldOther042) bound
  exact oldOther042_first_cover order e.2 included

theorem fixedOriginalNineDisposition_331 : OriginalNineDispositionAt 331 := by
  intro r found
  have fixed : originalNineRows[331]? = some [320, 504, 504, 384, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther042.length := by decide +kernel
  let e := oldOther042[1]'bound
  have included : e ∈ oldOther042 := List.getElem_mem (l := oldOther042) bound
  exact oldOther042_first_cover order e.2 included

theorem fixedOriginalNineDisposition_332 : OriginalNineDispositionAt 332 := by
  intro r found
  have fixed : originalNineRows[332]? = some [320, 504, 504, 384, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 6 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[6]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_333 : OriginalNineDispositionAt 333 := by
  intro r found
  have fixed : originalNineRows[333]? = some [320, 504, 504, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther043.length := by decide +kernel
  let e := oldOther043[0]'bound
  have included : e ∈ oldOther043 := List.getElem_mem (l := oldOther043) bound
  exact oldOther043_first_cover order e.2 included

theorem fixedOriginalNineDisposition_334 : OriginalNineDispositionAt 334 := by
  intro r found
  have fixed : originalNineRows[334]? = some [328, 496, 504, 0, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther043.length := by decide +kernel
  let e := oldOther043[1]'bound
  have included : e ∈ oldOther043 := List.getElem_mem (l := oldOther043) bound
  exact oldOther043_first_cover order e.2 included

theorem fixedOriginalNineDisposition_335 : OriginalNineDispositionAt 335 := by
  intro r found
  have fixed : originalNineRows[335]? = some [328, 496, 504, 0, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther044.length := by decide +kernel
  let e := oldOther044[0]'bound
  have included : e ∈ oldOther044 := List.getElem_mem (l := oldOther044) bound
  exact oldOther044_first_cover order e.2 included

theorem originalNineDispositions_window013 (i : Nat) (inside : i ∈ List.range' 312 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 ∨ i = 320 ∨ i = 321 ∨ i = 322 ∨ i = 323 ∨ i = 324 ∨ i = 325 ∨ i = 326 ∨ i = 327 ∨ i = 328 ∨ i = 329 ∨ i = 330 ∨ i = 331 ∨ i = 332 ∨ i = 333 ∨ i = 334 ∨ i = 335 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_312
  · exact fixedOriginalNineDisposition_313
  · exact fixedOriginalNineDisposition_314
  · exact fixedOriginalNineDisposition_315
  · exact fixedOriginalNineDisposition_316
  · exact fixedOriginalNineDisposition_317
  · exact fixedOriginalNineDisposition_318
  · exact fixedOriginalNineDisposition_319
  · exact fixedOriginalNineDisposition_320
  · exact fixedOriginalNineDisposition_321
  · exact fixedOriginalNineDisposition_322
  · exact fixedOriginalNineDisposition_323
  · exact fixedOriginalNineDisposition_324
  · exact fixedOriginalNineDisposition_325
  · exact fixedOriginalNineDisposition_326
  · exact fixedOriginalNineDisposition_327
  · exact fixedOriginalNineDisposition_328
  · exact fixedOriginalNineDisposition_329
  · exact fixedOriginalNineDisposition_330
  · exact fixedOriginalNineDisposition_331
  · exact fixedOriginalNineDisposition_332
  · exact fixedOriginalNineDisposition_333
  · exact fixedOriginalNineDisposition_334
  · exact fixedOriginalNineDisposition_335

#print axioms originalNineDispositions_window013

end FiniteTopology.R865SortedCorePrefix
