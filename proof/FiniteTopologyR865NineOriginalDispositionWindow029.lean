module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther150
public import FiniteTopologyR865NineOldTargetDeletion004
public import FiniteTopologyR865NineOldTargetOther151
public import FiniteTopologyR865NineOldTargetOther152
public import FiniteTopologyR865NineOldTargetOther153
public import FiniteTopologyR865NineOldTargetOther154
public import FiniteTopologyR865NineOldTargetOther155
public import FiniteTopologyR865NineOldTargetDeletion005

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_696 : OriginalNineDispositionAt 696 := by
  intro r found
  have fixed : originalNineRows[696]? = some [488, 496, 504, 0, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther150.length := by decide +kernel
  let e := oldOther150[1]'bound
  have included : e ∈ oldOther150 := List.getElem_mem (l := oldOther150) bound
  exact oldOther150_first_cover order e.2 included

theorem fixedOriginalNineDisposition_697 : OriginalNineDispositionAt 697 := by
  intro r found
  have fixed : originalNineRows[697]? = some [488, 496, 504, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 8 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[8]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_698 : OriginalNineDispositionAt 698 := by
  intro r found
  have fixed : originalNineRows[698]? = some [488, 496, 504, 96, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther151.length := by decide +kernel
  let e := oldOther151[0]'bound
  have included : e ∈ oldOther151 := List.getElem_mem (l := oldOther151) bound
  exact oldOther151_first_cover order e.2 included

theorem fixedOriginalNineDisposition_699 : OriginalNineDispositionAt 699 := by
  intro r found
  have fixed : originalNineRows[699]? = some [488, 496, 504, 192, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 9 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[9]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_700 : OriginalNineDispositionAt 700 := by
  intro r found
  have fixed : originalNineRows[700]? = some [488, 496, 504, 288, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther151.length := by decide +kernel
  let e := oldOther151[1]'bound
  have included : e ∈ oldOther151 := List.getElem_mem (l := oldOther151) bound
  exact oldOther151_first_cover order e.2 included

theorem fixedOriginalNineDisposition_701 : OriginalNineDispositionAt 701 := by
  intro r found
  have fixed : originalNineRows[701]? = some [488, 496, 504, 320, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther152.length := by decide +kernel
  let e := oldOther152[0]'bound
  have included : e ∈ oldOther152 := List.getElem_mem (l := oldOther152) bound
  exact oldOther152_first_cover order e.2 included

theorem fixedOriginalNineDisposition_702 : OriginalNineDispositionAt 702 := by
  intro r found
  have fixed : originalNineRows[702]? = some [488, 496, 504, 320, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 10 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[10]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_703 : OriginalNineDispositionAt 703 := by
  intro r found
  have fixed : originalNineRows[703]? = some [488, 496, 504, 320, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 11 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[11]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_704 : OriginalNineDispositionAt 704 := by
  intro r found
  have fixed : originalNineRows[704]? = some [488, 496, 504, 320, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 12 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[12]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_705 : OriginalNineDispositionAt 705 := by
  intro r found
  have fixed : originalNineRows[705]? = some [488, 496, 504, 384, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther152.length := by decide +kernel
  let e := oldOther152[1]'bound
  have included : e ∈ oldOther152 := List.getElem_mem (l := oldOther152) bound
  exact oldOther152_first_cover order e.2 included

theorem fixedOriginalNineDisposition_706 : OriginalNineDispositionAt 706 := by
  intro r found
  have fixed : originalNineRows[706]? = some [488, 496, 504, 384, 384, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther153.length := by decide +kernel
  let e := oldOther153[0]'bound
  have included : e ∈ oldOther153 := List.getElem_mem (l := oldOther153) bound
  exact oldOther153_first_cover order e.2 included

theorem fixedOriginalNineDisposition_707 : OriginalNineDispositionAt 707 := by
  intro r found
  have fixed : originalNineRows[707]? = some [488, 496, 504, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 13 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[13]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_708 : OriginalNineDispositionAt 708 := by
  intro r found
  have fixed : originalNineRows[708]? = some [488, 496, 504, 384, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther153.length := by decide +kernel
  let e := oldOther153[1]'bound
  have included : e ∈ oldOther153 := List.getElem_mem (l := oldOther153) bound
  exact oldOther153_first_cover order e.2 included

theorem fixedOriginalNineDisposition_709 : OriginalNineDispositionAt 709 := by
  intro r found
  have fixed : originalNineRows[709]? = some [488, 496, 504, 384, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther154.length := by decide +kernel
  let e := oldOther154[0]'bound
  have included : e ∈ oldOther154 := List.getElem_mem (l := oldOther154) bound
  exact oldOther154_first_cover order e.2 included

theorem fixedOriginalNineDisposition_710 : OriginalNineDispositionAt 710 := by
  intro r found
  have fixed : originalNineRows[710]? = some [488, 496, 504, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 14 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[14]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_711 : OriginalNineDispositionAt 711 := by
  intro r found
  have fixed : originalNineRows[711]? = some [488, 496, 504, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther154.length := by decide +kernel
  let e := oldOther154[1]'bound
  have included : e ∈ oldOther154 := List.getElem_mem (l := oldOther154) bound
  exact oldOther154_first_cover order e.2 included

theorem fixedOriginalNineDisposition_712 : OriginalNineDispositionAt 712 := by
  intro r found
  have fixed : originalNineRows[712]? = some [488, 496, 504, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 15 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[15]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_713 : OriginalNineDispositionAt 713 := by
  intro r found
  have fixed : originalNineRows[713]? = some [488, 496, 504, 448, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 16 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[16]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_714 : OriginalNineDispositionAt 714 := by
  intro r found
  have fixed : originalNineRows[714]? = some [488, 496, 504, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 17 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[17]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_715 : OriginalNineDispositionAt 715 := by
  intro r found
  have fixed : originalNineRows[715]? = some [496, 496, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_716 : OriginalNineDispositionAt 716 := by
  intro r found
  have fixed : originalNineRows[716]? = some [496, 496, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther155.length := by decide +kernel
  let e := oldOther155[0]'bound
  have included : e ∈ oldOther155 := List.getElem_mem (l := oldOther155) bound
  exact oldOther155_first_cover order e.2 included

theorem fixedOriginalNineDisposition_717 : OriginalNineDispositionAt 717 := by
  intro r found
  have fixed : originalNineRows[717]? = some [496, 496, 496, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[0]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_718 : OriginalNineDispositionAt 718 := by
  intro r found
  have fixed : originalNineRows[718]? = some [496, 496, 496, 496, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[1]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_719 : OriginalNineDispositionAt 719 := by
  intro r found
  have fixed : originalNineRows[719]? = some [496, 504, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window029 (i : Nat) (inside : i ∈ List.range' 696 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 696 ∨ i = 697 ∨ i = 698 ∨ i = 699 ∨ i = 700 ∨ i = 701 ∨ i = 702 ∨ i = 703 ∨ i = 704 ∨ i = 705 ∨ i = 706 ∨ i = 707 ∨ i = 708 ∨ i = 709 ∨ i = 710 ∨ i = 711 ∨ i = 712 ∨ i = 713 ∨ i = 714 ∨ i = 715 ∨ i = 716 ∨ i = 717 ∨ i = 718 ∨ i = 719 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_696
  · exact fixedOriginalNineDisposition_697
  · exact fixedOriginalNineDisposition_698
  · exact fixedOriginalNineDisposition_699
  · exact fixedOriginalNineDisposition_700
  · exact fixedOriginalNineDisposition_701
  · exact fixedOriginalNineDisposition_702
  · exact fixedOriginalNineDisposition_703
  · exact fixedOriginalNineDisposition_704
  · exact fixedOriginalNineDisposition_705
  · exact fixedOriginalNineDisposition_706
  · exact fixedOriginalNineDisposition_707
  · exact fixedOriginalNineDisposition_708
  · exact fixedOriginalNineDisposition_709
  · exact fixedOriginalNineDisposition_710
  · exact fixedOriginalNineDisposition_711
  · exact fixedOriginalNineDisposition_712
  · exact fixedOriginalNineDisposition_713
  · exact fixedOriginalNineDisposition_714
  · exact fixedOriginalNineDisposition_715
  · exact fixedOriginalNineDisposition_716
  · exact fixedOriginalNineDisposition_717
  · exact fixedOriginalNineDisposition_718
  · exact fixedOriginalNineDisposition_719

#print axioms originalNineDispositions_window029

end FiniteTopology.R865SortedCorePrefix
