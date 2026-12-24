module

public import ThirteenShallowEightLowerTargetProofSupport
public import FiniteTopologyLSCategoricalPieces
public import FiniteTopologyLSFirstSubdivisionBeatCover

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerCores

open FiniteTopology Topology
open ThirteenShallowEightSeven (CycleWitness CocycleRows ordinary_lower_of_cycle_bank)

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q032

def coreRows : Rows := [120, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9, 5], [0, 0, 0, 0, 4, 0, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [5, 5, 5, 3, 5, 5, 6, 7, 8, 5, 10], [0, 0, 0, 3, 0, 0, 6, 7, 8, 0, 10]]⟩,
  ⟨[0, 1, 2, 5],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 1, 3, 4, 5, 6, 1, 8, 9, 10], [0, 5, 5, 3, 4, 5, 6, 5, 8, 9, 10], [0, 0, 0, 3, 4, 0, 6, 0, 8, 9, 10]]⟩,
  ⟨[1, 2, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 1, 3, 4, 5, 6, 7, 1, 9, 10], [0, 5, 5, 3, 4, 5, 6, 7, 5, 9, 10], [0, 0, 0, 3, 4, 0, 6, 7, 0, 9, 10]]⟩]
def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[8, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[8, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[9, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 6) : CycleWitness 11 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 6, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 6, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 6, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 6 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 130, 132, 256, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [17552, 153389056, 306778400, 48, 0, 0, 384, 0, 0, 7168, 0, 0, 0, 114688, 0, 0, 0, 786432, 0, 0, 6291456, 0, 0, 50331648, 0, 0, 402653184, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[20, 514, 1026, 33, 516, 68, 36, 132, 12], [⟨0,10,true⟩, ⟨3,5,true⟩, ⟨5,2,false⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨10,9,false⟩, ⟨9,12,true⟩, ⟨12,2,false⟩, ⟨13,16,true⟩, ⟨16,2,false⟩, ⟨17,19,true⟩, ⟨19,2,false⟩, ⟨2,25,true⟩, ⟨25,23,false⟩, ⟨23,24,true⟩, ⟨24,1,false⟩, ⟨1,27,true⟩, ⟨26,27,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[34, 258, 65, 17, 130, 9, 260, 1028, 66], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨0,14,true⟩, ⟨9,11,true⟩, ⟨11,1,false⟩, ⟨14,13,false⟩, ⟨13,15,true⟩, ⟨15,1,false⟩, ⟨17,18,true⟩, ⟨18,1,false⟩, ⟨1,21,true⟩, ⟨21,20,false⟩, ⟨20,22,true⟩, ⟨22,2,false⟩, ⟨2,28,true⟩, ⟨26,28,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q032

namespace Q033

def coreRows : Rows := [248, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9, 5], [0, 0, 0, 0, 4, 0, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [5, 5, 5, 3, 5, 5, 6, 7, 8, 5, 10], [0, 0, 0, 3, 0, 0, 6, 7, 8, 0, 10]]⟩,
  ⟨[0, 1, 2, 5],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10]]⟩,
  ⟨[1, 2, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 1, 3, 4, 5, 6, 7, 1, 9, 10], [0, 5, 5, 3, 4, 5, 6, 7, 5, 9, 10], [0, 0, 0, 3, 4, 0, 6, 7, 0, 9, 10]]⟩]
def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[8, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[8, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[9, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 6) : CycleWitness 11 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 6, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 6, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 6, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 6 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 132, 256, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [279696, 306743296, 613486880, 48, 0, 0, 384, 0, 0, 7168, 0, 0, 0, 114688, 0, 0, 0, 1835008, 0, 0, 0, 12582912, 0, 0, 100663296, 0, 0, 805306368, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[514, 17, 12, 129, 33, 258, 36, 1028, 130], [⟨3,5,true⟩, ⟨5,2,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨21,22,true⟩, ⟨22,1,false⟩, ⟨24,25,true⟩, ⟨25,1,false⟩, ⟨1,19,true⟩, ⟨19,17,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨0,10,true⟩, ⟨10,9,false⟩, ⟨9,12,true⟩, ⟨12,2,false⟩, ⟨2,29,true⟩, ⟨27,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[66, 65, 260, 9, 68, 20, 516, 132, 34, 1026], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨0,14,true⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨9,11,true⟩, ⟨11,1,false⟩, ⟨14,13,false⟩, ⟨17,20,true⟩, ⟨20,2,false⟩, ⟨21,23,true⟩, ⟨23,2,false⟩, ⟨24,26,true⟩, ⟨26,2,false⟩, ⟨2,16,true⟩, ⟨16,13,false⟩, ⟨13,15,true⟩, ⟨15,1,false⟩, ⟨1,28,true⟩, ⟨27,28,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q033

namespace Q034

def coreRows : Rows := [504, 1792, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [8, 8, 8, 8, 4, 5, 6, 7, 8, 9, 8], [0, 0, 0, 0, 4, 5, 6, 7, 0, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [8, 8, 8, 3, 8, 5, 6, 7, 8, 8, 10], [0, 0, 0, 3, 0, 5, 6, 7, 0, 0, 10]]⟩,
  ⟨[0, 2, 5],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 5, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 0, 3, 4, 0, 6, 7, 8, 9, 10]]⟩,
  ⟨[0, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[0, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 0, 3, 4, 5, 6, 0, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 7, 0, 9, 10]]⟩]
def tips : Fin 6 → Fin 11 := ![3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 6) : CycleWitness 11 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 6, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 6, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 6, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 6 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 36, 64, 65, 68, 128, 129, 132, 256, 257, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [599184, 76546048, 153241888, 48, 0, 0, 384, 0, 0, 3072, 0, 0, 24576, 0, 0, 196608, 0, 0, 3670016, 0, 0, 0, 25165824, 0, 0, 201326592, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 132, 65, 1026, 36, 514, 257, 12, 1028], [⟨9,11,true⟩, ⟨11,2,false⟩, ⟨12,13,true⟩, ⟨13,0,false⟩, ⟨15,17,true⟩, ⟨17,2,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,5,true⟩, ⟨5,2,false⟩, ⟨2,27,true⟩, ⟨22,23,true⟩, ⟨23,1,false⟩, ⟨1,26,true⟩, ⟨26,25,false⟩, ⟨25,27,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[258, 260, 17, 129, 20, 516, 68, 33], [⟨1,20,true⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨12,14,true⟩, ⟨14,2,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨0,7,true⟩, ⟨7,6,false⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨20,18,false⟩, ⟨18,21,true⟩, ⟨21,2,false⟩, ⟨2,24,true⟩, ⟨22,24,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q034

namespace Q035

def coreRows : Rows := [504, 1920, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [7, 7, 7, 7, 4, 5, 6, 7, 8, 9, 7], [0, 0, 0, 0, 4, 5, 6, 0, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [7, 7, 7, 3, 7, 5, 6, 7, 8, 7, 10], [0, 0, 0, 3, 0, 5, 6, 0, 8, 0, 10]]⟩,
  ⟨[0, 2, 5],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 5, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 0, 3, 4, 0, 6, 7, 8, 9, 10]]⟩,
  ⟨[0, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 7, 0, 9, 10]]⟩]
def tips : Fin 6 → Fin 11 := ![3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 6) : CycleWitness 11 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 6, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 6, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 6, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 6 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 36, 64, 65, 68, 128, 129, 130, 132, 256, 257, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [1123472, 153223168, 306465056, 48, 0, 0, 384, 0, 0, 3072, 0, 0, 24576, 0, 0, 458752, 0, 0, 0, 7340032, 0, 0, 0, 50331648, 0, 0, 402653184, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[132, 514, 65, 129, 36, 130, 17, 258, 9], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨9,11,true⟩, ⟨11,2,false⟩, ⟨2,18,true⟩, ⟨12,13,true⟩, ⟨13,0,false⟩, ⟨0,16,true⟩, ⟨16,15,false⟩, ⟨18,15,false⟩, ⟨15,17,true⟩, ⟨17,1,false⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨1,24,true⟩, ⟨23,24,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[33, 1026, 257, 68, 260, 12, 20, 1028, 516], [⟨1,27,true⟩, ⟨3,5,true⟩, ⟨5,2,false⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨0,20,true⟩, ⟨12,14,true⟩, ⟨14,2,false⟩, ⟨20,19,false⟩, ⟨19,22,true⟩, ⟨22,2,false⟩, ⟨23,25,true⟩, ⟨25,2,false⟩, ⟨2,28,true⟩, ⟨27,26,false⟩, ⟨26,28,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q035

end ThirteenShallowEightLowerTargets.LowerCores
