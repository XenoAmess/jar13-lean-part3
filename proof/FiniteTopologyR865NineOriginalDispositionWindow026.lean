module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther125
public import FiniteTopologyR865NineOldTargetDeletion003
public import FiniteTopologyR865NineOldTargetOther126
public import FiniteTopologyR865NineOldTargetOther127
public import FiniteTopologyR865NineOldTargetOther128
public import FiniteTopologyR865NineOldTargetDeletion004
public import FiniteTopologyR865NineOldTargetOther129

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_624 : OriginalNineDispositionAt 624 := by
  intro r found
  have fixed : originalNineRows[624]? = some [472, 488, 496, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_625 : OriginalNineDispositionAt 625 := by
  intro r found
  have fixed : originalNineRows[625]? = some [472, 488, 496, 0, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther125.length := by decide +kernel
  let e := oldOther125[0]'bound
  have included : e ∈ oldOther125 := List.getElem_mem (l := oldOther125) bound
  exact oldOther125_first_cover order e.2 included

theorem fixedOriginalNineDisposition_626 : OriginalNineDispositionAt 626 := by
  intro r found
  have fixed : originalNineRows[626]? = some [472, 488, 496, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther125.length := by decide +kernel
  let e := oldOther125[1]'bound
  have included : e ∈ oldOther125 := List.getElem_mem (l := oldOther125) bound
  exact oldOther125_first_cover order e.2 included

theorem fixedOriginalNineDisposition_627 : OriginalNineDispositionAt 627 := by
  intro r found
  have fixed : originalNineRows[627]? = some [472, 488, 496, 0, 0, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 7 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[7]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_628 : OriginalNineDispositionAt 628 := by
  intro r found
  have fixed : originalNineRows[628]? = some [472, 488, 496, 0, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther126.length := by decide +kernel
  let e := oldOther126[0]'bound
  have included : e ∈ oldOther126 := List.getElem_mem (l := oldOther126) bound
  exact oldOther126_first_cover order e.2 included

theorem fixedOriginalNineDisposition_629 : OriginalNineDispositionAt 629 := by
  intro r found
  have fixed : originalNineRows[629]? = some [472, 488, 496, 0, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther126.length := by decide +kernel
  let e := oldOther126[1]'bound
  have included : e ∈ oldOther126 := List.getElem_mem (l := oldOther126) bound
  exact oldOther126_first_cover order e.2 included

theorem fixedOriginalNineDisposition_630 : OriginalNineDispositionAt 630 := by
  intro r found
  have fixed : originalNineRows[630]? = some [472, 488, 496, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther127.length := by decide +kernel
  let e := oldOther127[0]'bound
  have included : e ∈ oldOther127 := List.getElem_mem (l := oldOther127) bound
  exact oldOther127_first_cover order e.2 included

theorem fixedOriginalNineDisposition_631 : OriginalNineDispositionAt 631 := by
  intro r found
  have fixed : originalNineRows[631]? = some [472, 488, 496, 0, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 8 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[8]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_632 : OriginalNineDispositionAt 632 := by
  intro r found
  have fixed : originalNineRows[632]? = some [472, 488, 496, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 9 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[9]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_633 : OriginalNineDispositionAt 633 := by
  intro r found
  have fixed : originalNineRows[633]? = some [472, 488, 496, 192, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther127.length := by decide +kernel
  let e := oldOther127[1]'bound
  have included : e ∈ oldOther127 := List.getElem_mem (l := oldOther127) bound
  exact oldOther127_first_cover order e.2 included

theorem fixedOriginalNineDisposition_634 : OriginalNineDispositionAt 634 := by
  intro r found
  have fixed : originalNineRows[634]? = some [472, 488, 496, 320, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 10 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[10]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_635 : OriginalNineDispositionAt 635 := by
  intro r found
  have fixed : originalNineRows[635]? = some [472, 488, 496, 320, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 11 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[11]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_636 : OriginalNineDispositionAt 636 := by
  intro r found
  have fixed : originalNineRows[636]? = some [472, 488, 496, 384, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther128.length := by decide +kernel
  let e := oldOther128[0]'bound
  have included : e ∈ oldOther128 := List.getElem_mem (l := oldOther128) bound
  exact oldOther128_first_cover order e.2 included

theorem fixedOriginalNineDisposition_637 : OriginalNineDispositionAt 637 := by
  intro r found
  have fixed : originalNineRows[637]? = some [472, 488, 496, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 12 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[12]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_638 : OriginalNineDispositionAt 638 := by
  intro r found
  have fixed : originalNineRows[638]? = some [472, 488, 496, 384, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 13 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[13]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_639 : OriginalNineDispositionAt 639 := by
  intro r found
  have fixed : originalNineRows[639]? = some [472, 488, 496, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 14 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[14]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_640 : OriginalNineDispositionAt 640 := by
  intro r found
  have fixed : originalNineRows[640]? = some [472, 488, 496, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 15 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[15]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_641 : OriginalNineDispositionAt 641 := by
  intro r found
  have fixed : originalNineRows[641]? = some [480, 440, 472, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 16 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[16]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_642 : OriginalNineDispositionAt 642 := by
  intro r found
  have fixed : originalNineRows[642]? = some [480, 472, 504, 0, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther128.length := by decide +kernel
  let e := oldOther128[1]'bound
  have included : e ∈ oldOther128 := List.getElem_mem (l := oldOther128) bound
  exact oldOther128_first_cover order e.2 included

theorem fixedOriginalNineDisposition_643 : OriginalNineDispositionAt 643 := by
  intro r found
  have fixed : originalNineRows[643]? = some [480, 472, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 17 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[17]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_644 : OriginalNineDispositionAt 644 := by
  intro r found
  have fixed : originalNineRows[644]? = some [480, 480, 480, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_645 : OriginalNineDispositionAt 645 := by
  intro r found
  have fixed : originalNineRows[645]? = some [480, 480, 480, 480, 480, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[0]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_646 : OriginalNineDispositionAt 646 := by
  intro r found
  have fixed : originalNineRows[646]? = some [480, 480, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_647 : OriginalNineDispositionAt 647 := by
  intro r found
  have fixed : originalNineRows[647]? = some [480, 480, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther129.length := by decide +kernel
  let e := oldOther129[0]'bound
  have included : e ∈ oldOther129 := List.getElem_mem (l := oldOther129) bound
  exact oldOther129_first_cover order e.2 included

theorem originalNineDispositions_window026 (i : Nat) (inside : i ∈ List.range' 624 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 624 ∨ i = 625 ∨ i = 626 ∨ i = 627 ∨ i = 628 ∨ i = 629 ∨ i = 630 ∨ i = 631 ∨ i = 632 ∨ i = 633 ∨ i = 634 ∨ i = 635 ∨ i = 636 ∨ i = 637 ∨ i = 638 ∨ i = 639 ∨ i = 640 ∨ i = 641 ∨ i = 642 ∨ i = 643 ∨ i = 644 ∨ i = 645 ∨ i = 646 ∨ i = 647 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_624
  · exact fixedOriginalNineDisposition_625
  · exact fixedOriginalNineDisposition_626
  · exact fixedOriginalNineDisposition_627
  · exact fixedOriginalNineDisposition_628
  · exact fixedOriginalNineDisposition_629
  · exact fixedOriginalNineDisposition_630
  · exact fixedOriginalNineDisposition_631
  · exact fixedOriginalNineDisposition_632
  · exact fixedOriginalNineDisposition_633
  · exact fixedOriginalNineDisposition_634
  · exact fixedOriginalNineDisposition_635
  · exact fixedOriginalNineDisposition_636
  · exact fixedOriginalNineDisposition_637
  · exact fixedOriginalNineDisposition_638
  · exact fixedOriginalNineDisposition_639
  · exact fixedOriginalNineDisposition_640
  · exact fixedOriginalNineDisposition_641
  · exact fixedOriginalNineDisposition_642
  · exact fixedOriginalNineDisposition_643
  · exact fixedOriginalNineDisposition_644
  · exact fixedOriginalNineDisposition_645
  · exact fixedOriginalNineDisposition_646
  · exact fixedOriginalNineDisposition_647

#print axioms originalNineDispositions_window026

end FiniteTopology.R865SortedCorePrefix
