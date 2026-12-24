module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther117
public import FiniteTopologyR865NineOldTargetOther118
public import FiniteTopologyR865NineOldTargetDeletion003
public import FiniteTopologyR865NineOldTargetOther119
public import FiniteTopologyR865NineOldTargetOther120
public import FiniteTopologyR865NineOldTargetOther121
public import FiniteTopologyR865NineOldTargetOther122
public import FiniteTopologyR865NineOldTargetOther123
public import FiniteTopologyR865NineOldTargetOther124

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_600 : OriginalNineDispositionAt 600 := by
  intro r found
  have fixed : originalNineRows[600]? = some [464, 464, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_601 : OriginalNineDispositionAt 601 := by
  intro r found
  have fixed : originalNineRows[601]? = some [464, 464, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther117.length := by decide +kernel
  let e := oldOther117[0]'bound
  have included : e ∈ oldOther117 := List.getElem_mem (l := oldOther117) bound
  exact oldOther117_first_cover order e.2 included

theorem fixedOriginalNineDisposition_602 : OriginalNineDispositionAt 602 := by
  intro r found
  have fixed : originalNineRows[602]? = some [464, 464, 480, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther117.length := by decide +kernel
  let e := oldOther117[1]'bound
  have included : e ∈ oldOther117 := List.getElem_mem (l := oldOther117) bound
  exact oldOther117_first_cover order e.2 included

theorem fixedOriginalNineDisposition_603 : OriginalNineDispositionAt 603 := by
  intro r found
  have fixed : originalNineRows[603]? = some [464, 464, 480, 480, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther118.length := by decide +kernel
  let e := oldOther118[0]'bound
  have included : e ∈ oldOther118 := List.getElem_mem (l := oldOther118) bound
  exact oldOther118_first_cover order e.2 included

theorem fixedOriginalNineDisposition_604 : OriginalNineDispositionAt 604 := by
  intro r found
  have fixed : originalNineRows[604]? = some [464, 464, 480, 480, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther118.length := by decide +kernel
  let e := oldOther118[1]'bound
  have included : e ∈ oldOther118 := List.getElem_mem (l := oldOther118) bound
  exact oldOther118_first_cover order e.2 included

theorem fixedOriginalNineDisposition_605 : OriginalNineDispositionAt 605 := by
  intro r found
  have fixed : originalNineRows[605]? = some [464, 464, 480, 480, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 2 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[2]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_606 : OriginalNineDispositionAt 606 := by
  intro r found
  have fixed : originalNineRows[606]? = some [464, 480, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_607 : OriginalNineDispositionAt 607 := by
  intro r found
  have fixed : originalNineRows[607]? = some [464, 480, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther119.length := by decide +kernel
  let e := oldOther119[0]'bound
  have included : e ∈ oldOther119 := List.getElem_mem (l := oldOther119) bound
  exact oldOther119_first_cover order e.2 included

theorem fixedOriginalNineDisposition_608 : OriginalNineDispositionAt 608 := by
  intro r found
  have fixed : originalNineRows[608]? = some [464, 480, 480, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther119.length := by decide +kernel
  let e := oldOther119[1]'bound
  have included : e ∈ oldOther119 := List.getElem_mem (l := oldOther119) bound
  exact oldOther119_first_cover order e.2 included

theorem fixedOriginalNineDisposition_609 : OriginalNineDispositionAt 609 := by
  intro r found
  have fixed : originalNineRows[609]? = some [464, 480, 480, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther120.length := by decide +kernel
  let e := oldOther120[0]'bound
  have included : e ∈ oldOther120 := List.getElem_mem (l := oldOther120) bound
  exact oldOther120_first_cover order e.2 included

theorem fixedOriginalNineDisposition_610 : OriginalNineDispositionAt 610 := by
  intro r found
  have fixed : originalNineRows[610]? = some [464, 480, 480, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther120.length := by decide +kernel
  let e := oldOther120[1]'bound
  have included : e ∈ oldOther120 := List.getElem_mem (l := oldOther120) bound
  exact oldOther120_first_cover order e.2 included

theorem fixedOriginalNineDisposition_611 : OriginalNineDispositionAt 611 := by
  intro r found
  have fixed : originalNineRows[611]? = some [464, 480, 480, 496, 384, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther121.length := by decide +kernel
  let e := oldOther121[0]'bound
  have included : e ∈ oldOther121 := List.getElem_mem (l := oldOther121) bound
  exact oldOther121_first_cover order e.2 included

theorem fixedOriginalNineDisposition_612 : OriginalNineDispositionAt 612 := by
  intro r found
  have fixed : originalNineRows[612]? = some [464, 480, 480, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 3 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[3]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_613 : OriginalNineDispositionAt 613 := by
  intro r found
  have fixed : originalNineRows[613]? = some [464, 480, 480, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 4 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[4]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_614 : OriginalNineDispositionAt 614 := by
  intro r found
  have fixed : originalNineRows[614]? = some [464, 480, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_615 : OriginalNineDispositionAt 615 := by
  intro r found
  have fixed : originalNineRows[615]? = some [464, 480, 496, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther121.length := by decide +kernel
  let e := oldOther121[1]'bound
  have included : e ∈ oldOther121 := List.getElem_mem (l := oldOther121) bound
  exact oldOther121_first_cover order e.2 included

theorem fixedOriginalNineDisposition_616 : OriginalNineDispositionAt 616 := by
  intro r found
  have fixed : originalNineRows[616]? = some [464, 480, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther122.length := by decide +kernel
  let e := oldOther122[0]'bound
  have included : e ∈ oldOther122 := List.getElem_mem (l := oldOther122) bound
  exact oldOther122_first_cover order e.2 included

theorem fixedOriginalNineDisposition_617 : OriginalNineDispositionAt 617 := by
  intro r found
  have fixed : originalNineRows[617]? = some [464, 480, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther122.length := by decide +kernel
  let e := oldOther122[1]'bound
  have included : e ∈ oldOther122 := List.getElem_mem (l := oldOther122) bound
  exact oldOther122_first_cover order e.2 included

theorem fixedOriginalNineDisposition_618 : OriginalNineDispositionAt 618 := by
  intro r found
  have fixed : originalNineRows[618]? = some [464, 480, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther123.length := by decide +kernel
  let e := oldOther123[0]'bound
  have included : e ∈ oldOther123 := List.getElem_mem (l := oldOther123) bound
  exact oldOther123_first_cover order e.2 included

theorem fixedOriginalNineDisposition_619 : OriginalNineDispositionAt 619 := by
  intro r found
  have fixed : originalNineRows[619]? = some [464, 480, 496, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 5 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[5]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_620 : OriginalNineDispositionAt 620 := by
  intro r found
  have fixed : originalNineRows[620]? = some [464, 488, 504, 0, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther123.length := by decide +kernel
  let e := oldOther123[1]'bound
  have included : e ∈ oldOther123 := List.getElem_mem (l := oldOther123) bound
  exact oldOther123_first_cover order e.2 included

theorem fixedOriginalNineDisposition_621 : OriginalNineDispositionAt 621 := by
  intro r found
  have fixed : originalNineRows[621]? = some [464, 488, 504, 0, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther124.length := by decide +kernel
  let e := oldOther124[0]'bound
  have included : e ∈ oldOther124 := List.getElem_mem (l := oldOther124) bound
  exact oldOther124_first_cover order e.2 included

theorem fixedOriginalNineDisposition_622 : OriginalNineDispositionAt 622 := by
  intro r found
  have fixed : originalNineRows[622]? = some [464, 488, 504, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 6 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[6]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_623 : OriginalNineDispositionAt 623 := by
  intro r found
  have fixed : originalNineRows[623]? = some [464, 488, 504, 0, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther124.length := by decide +kernel
  let e := oldOther124[1]'bound
  have included : e ∈ oldOther124 := List.getElem_mem (l := oldOther124) bound
  exact oldOther124_first_cover order e.2 included

theorem originalNineDispositions_window025 (i : Nat) (inside : i ∈ List.range' 600 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 600 ∨ i = 601 ∨ i = 602 ∨ i = 603 ∨ i = 604 ∨ i = 605 ∨ i = 606 ∨ i = 607 ∨ i = 608 ∨ i = 609 ∨ i = 610 ∨ i = 611 ∨ i = 612 ∨ i = 613 ∨ i = 614 ∨ i = 615 ∨ i = 616 ∨ i = 617 ∨ i = 618 ∨ i = 619 ∨ i = 620 ∨ i = 621 ∨ i = 622 ∨ i = 623 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_600
  · exact fixedOriginalNineDisposition_601
  · exact fixedOriginalNineDisposition_602
  · exact fixedOriginalNineDisposition_603
  · exact fixedOriginalNineDisposition_604
  · exact fixedOriginalNineDisposition_605
  · exact fixedOriginalNineDisposition_606
  · exact fixedOriginalNineDisposition_607
  · exact fixedOriginalNineDisposition_608
  · exact fixedOriginalNineDisposition_609
  · exact fixedOriginalNineDisposition_610
  · exact fixedOriginalNineDisposition_611
  · exact fixedOriginalNineDisposition_612
  · exact fixedOriginalNineDisposition_613
  · exact fixedOriginalNineDisposition_614
  · exact fixedOriginalNineDisposition_615
  · exact fixedOriginalNineDisposition_616
  · exact fixedOriginalNineDisposition_617
  · exact fixedOriginalNineDisposition_618
  · exact fixedOriginalNineDisposition_619
  · exact fixedOriginalNineDisposition_620
  · exact fixedOriginalNineDisposition_621
  · exact fixedOriginalNineDisposition_622
  · exact fixedOriginalNineDisposition_623

#print axioms originalNineDispositions_window025

end FiniteTopology.R865SortedCorePrefix
