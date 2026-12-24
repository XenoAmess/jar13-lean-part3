module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00017To00029
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00029To00041
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00041To00053
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00053To00065
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00065To00077
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00077To00089

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00017To00081

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00017To00025

def models : List (Nat × Rows) := [(747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00017.rows), (749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00018.rows), (767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00019.rows), (853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00020.rows), (861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00021.rows), (869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00022.rows), (893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00023.rows), (894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00024.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00024.first_cover

end Block00017To00025

namespace Block00025To00033

def models : List (Nat × Rows) := [(969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00025.rows), (970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00026.rows), (1004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00027.rows), (1020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00028.rows), (1050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00029.rows), (1062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00030.rows), (1072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00031.rows), (1074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00032.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00032.first_cover

end Block00025To00033

namespace Block00033To00041

def models : List (Nat × Rows) := [(1097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00033.rows), (1106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00034.rows), (1198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00035.rows), (1203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00036.rows), (1204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00037.rows), (1252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00038.rows), (1470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00039.rows), (1495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00040.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00040.first_cover

end Block00033To00041

namespace Block00041To00049

def models : List (Nat × Rows) := [(1528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00041.rows), (1619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00042.rows), (1620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00043.rows), (1626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00044.rows), (1655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00045.rows), (1657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00046.rows), (1675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00047.rows), (358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00048.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00048.first_cover

end Block00041To00049

namespace Block00049To00057

def models : List (Nat × Rows) := [(406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00049.rows), (619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00050.rows), (723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00051.rows), (765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00052.rows), (794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00053.rows), (838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00054.rows), (871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00055.rows), (873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00056.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00056.first_cover

end Block00049To00057

namespace Block00057To00065

def models : List (Nat × Rows) := [(902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00057.rows), (935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00058.rows), (1531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00059.rows), (44, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00060.rows), (45, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00061.rows), (130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00062.rows), (135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00063.rows), (136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00064.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00064.first_cover

end Block00057To00065

namespace Block00065To00073

def models : List (Nat × Rows) := [(263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00065.rows), (266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00066.rows), (273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00067.rows), (274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00068.rows), (276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00069.rows), (278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00070.rows), (340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00071.rows), (401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00072.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00072.first_cover

end Block00065To00073

namespace Block00073To00081

def models : List (Nat × Rows) := [(403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00073.rows), (411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00074.rows), (427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00075.rows), (434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00076.rows), (435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00077.rows), (496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00078.rows), (514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00079.rows), (515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00080.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00080.first_cover

end Block00073To00081


def models : List (Nat × Rows) := (((Block00017To00025.models ++ Block00025To00033.models) ++ (Block00033To00041.models ++ Block00041To00049.models)) ++ ((Block00049To00057.models ++ Block00057To00065.models) ++ (Block00065To00073.models ++ Block00073To00081.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00017To00025.indexed_dispositions Block00025To00033.indexed_dispositions) (DispositionBank.append Block00033To00041.indexed_dispositions Block00041To00049.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block00049To00057.indexed_dispositions Block00057To00065.indexed_dispositions) (DispositionBank.append Block00065To00073.indexed_dispositions Block00073To00081.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00017To00081
