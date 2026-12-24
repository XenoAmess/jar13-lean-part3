module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther029
public import FiniteTopologyR865NineOldTargetOther030
public import FiniteTopologyR865NineOldTargetOther031
public import FiniteTopologyR865NineOldTargetOther032
public import FiniteTopologyR865NineOldTargetDeletion001
public import FiniteTopologyR865NineOldTargetOther033
public import FiniteTopologyR865NineOldTargetOther034

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_288 : OriginalNineDispositionAt 288 := by
  intro r found
  have fixed : originalNineRows[288]? = some [320, 384, 384, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_289 : OriginalNineDispositionAt 289 := by
  intro r found
  have fixed : originalNineRows[289]? = some [320, 384, 384, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_290 : OriginalNineDispositionAt 290 := by
  intro r found
  have fixed : originalNineRows[290]? = some [320, 384, 384, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther029.length := by decide +kernel
  let e := oldOther029[1]'bound
  have included : e ∈ oldOther029 := List.getElem_mem (l := oldOther029) bound
  exact oldOther029_first_cover order e.2 included

theorem fixedOriginalNineDisposition_291 : OriginalNineDispositionAt 291 := by
  intro r found
  have fixed : originalNineRows[291]? = some [320, 384, 416, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_292 : OriginalNineDispositionAt 292 := by
  intro r found
  have fixed : originalNineRows[292]? = some [320, 384, 448, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_293 : OriginalNineDispositionAt 293 := by
  intro r found
  have fixed : originalNineRows[293]? = some [320, 384, 448, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_294 : OriginalNineDispositionAt 294 := by
  intro r found
  have fixed : originalNineRows[294]? = some [320, 384, 448, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther030.length := by decide +kernel
  let e := oldOther030[0]'bound
  have included : e ∈ oldOther030 := List.getElem_mem (l := oldOther030) bound
  exact oldOther030_first_cover order e.2 included

theorem fixedOriginalNineDisposition_295 : OriginalNineDispositionAt 295 := by
  intro r found
  have fixed : originalNineRows[295]? = some [320, 384, 480, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_296 : OriginalNineDispositionAt 296 := by
  intro r found
  have fixed : originalNineRows[296]? = some [320, 384, 480, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther030.length := by decide +kernel
  let e := oldOther030[1]'bound
  have included : e ∈ oldOther030 := List.getElem_mem (l := oldOther030) bound
  exact oldOther030_first_cover order e.2 included

theorem fixedOriginalNineDisposition_297 : OriginalNineDispositionAt 297 := by
  intro r found
  have fixed : originalNineRows[297]? = some [320, 384, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_298 : OriginalNineDispositionAt 298 := by
  intro r found
  have fixed : originalNineRows[298]? = some [320, 384, 496, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther031.length := by decide +kernel
  let e := oldOther031[0]'bound
  have included : e ∈ oldOther031 := List.getElem_mem (l := oldOther031) bound
  exact oldOther031_first_cover order e.2 included

theorem fixedOriginalNineDisposition_299 : OriginalNineDispositionAt 299 := by
  intro r found
  have fixed : originalNineRows[299]? = some [320, 384, 496, 496, 0, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther031.length := by decide +kernel
  let e := oldOther031[1]'bound
  have included : e ∈ oldOther031 := List.getElem_mem (l := oldOther031) bound
  exact oldOther031_first_cover order e.2 included

theorem fixedOriginalNineDisposition_300 : OriginalNineDispositionAt 300 := by
  intro r found
  have fixed : originalNineRows[300]? = some [320, 384, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther032.length := by decide +kernel
  let e := oldOther032[0]'bound
  have included : e ∈ oldOther032 := List.getElem_mem (l := oldOther032) bound
  exact oldOther032_first_cover order e.2 included

theorem fixedOriginalNineDisposition_301 : OriginalNineDispositionAt 301 := by
  intro r found
  have fixed : originalNineRows[301]? = some [320, 384, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther032.length := by decide +kernel
  let e := oldOther032[1]'bound
  have included : e ∈ oldOther032 := List.getElem_mem (l := oldOther032) bound
  exact oldOther032_first_cover order e.2 included

theorem fixedOriginalNineDisposition_302 : OriginalNineDispositionAt 302 := by
  intro r found
  have fixed : originalNineRows[302]? = some [320, 384, 496, 496, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 2 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[2]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_303 : OriginalNineDispositionAt 303 := by
  intro r found
  have fixed : originalNineRows[303]? = some [320, 384, 496, 496, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther033.length := by decide +kernel
  let e := oldOther033[0]'bound
  have included : e ∈ oldOther033 := List.getElem_mem (l := oldOther033) bound
  exact oldOther033_first_cover order e.2 included

theorem fixedOriginalNineDisposition_304 : OriginalNineDispositionAt 304 := by
  intro r found
  have fixed : originalNineRows[304]? = some [320, 400, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_305 : OriginalNineDispositionAt 305 := by
  intro r found
  have fixed : originalNineRows[305]? = some [320, 400, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther033.length := by decide +kernel
  let e := oldOther033[1]'bound
  have included : e ∈ oldOther033 := List.getElem_mem (l := oldOther033) bound
  exact oldOther033_first_cover order e.2 included

theorem fixedOriginalNineDisposition_306 : OriginalNineDispositionAt 306 := by
  intro r found
  have fixed : originalNineRows[306]? = some [320, 416, 416, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_307 : OriginalNineDispositionAt 307 := by
  intro r found
  have fixed : originalNineRows[307]? = some [320, 416, 448, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_308 : OriginalNineDispositionAt 308 := by
  intro r found
  have fixed : originalNineRows[308]? = some [320, 416, 448, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_309 : OriginalNineDispositionAt 309 := by
  intro r found
  have fixed : originalNineRows[309]? = some [320, 416, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther034.length := by decide +kernel
  let e := oldOther034[0]'bound
  have included : e ∈ oldOther034 := List.getElem_mem (l := oldOther034) bound
  exact oldOther034_first_cover order e.2 included

theorem fixedOriginalNineDisposition_310 : OriginalNineDispositionAt 310 := by
  intro r found
  have fixed : originalNineRows[310]? = some [320, 432, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_311 : OriginalNineDispositionAt 311 := by
  intro r found
  have fixed : originalNineRows[311]? = some [320, 432, 464, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther034.length := by decide +kernel
  let e := oldOther034[1]'bound
  have included : e ∈ oldOther034 := List.getElem_mem (l := oldOther034) bound
  exact oldOther034_first_cover order e.2 included

theorem originalNineDispositions_window012 (i : Nat) (inside : i ∈ List.range' 288 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 ∨ i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 ∨ i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_288
  · exact fixedOriginalNineDisposition_289
  · exact fixedOriginalNineDisposition_290
  · exact fixedOriginalNineDisposition_291
  · exact fixedOriginalNineDisposition_292
  · exact fixedOriginalNineDisposition_293
  · exact fixedOriginalNineDisposition_294
  · exact fixedOriginalNineDisposition_295
  · exact fixedOriginalNineDisposition_296
  · exact fixedOriginalNineDisposition_297
  · exact fixedOriginalNineDisposition_298
  · exact fixedOriginalNineDisposition_299
  · exact fixedOriginalNineDisposition_300
  · exact fixedOriginalNineDisposition_301
  · exact fixedOriginalNineDisposition_302
  · exact fixedOriginalNineDisposition_303
  · exact fixedOriginalNineDisposition_304
  · exact fixedOriginalNineDisposition_305
  · exact fixedOriginalNineDisposition_306
  · exact fixedOriginalNineDisposition_307
  · exact fixedOriginalNineDisposition_308
  · exact fixedOriginalNineDisposition_309
  · exact fixedOriginalNineDisposition_310
  · exact fixedOriginalNineDisposition_311

#print axioms originalNineDispositions_window012

end FiniteTopology.R865SortedCorePrefix
