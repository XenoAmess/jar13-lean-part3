module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00977To00989
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt00989To01001
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01001To01013
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01013To01025
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01025To01037
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01037To01049

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00977To01041

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block00977To00985

def models : List (Nat × Rows) := [(11940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00977.rows), (11986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00978.rows), (11988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00979.rows), (11992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00980.rows), (12000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00981.rows), (12058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00982.rows), (12098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00983.rows), (12110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00984.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00984.first_cover

end Block00977To00985

namespace Block00985To00993

def models : List (Nat × Rows) := [(12136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00985.rows), (12147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00986.rows), (12159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00987.rows), (12173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00988.rows), (12191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00989.rows), (12206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00990.rows), (12219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00991.rows), (12241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00992.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00992.first_cover

end Block00985To00993

namespace Block00993To01001

def models : List (Nat × Rows) := [(12276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00993.rows), (12292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00994.rows), (12316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00995.rows), (12318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00996.rows), (12321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00997.rows), (12330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00998.rows), (12350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00999.rows), (12351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01000.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart00999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01000.first_cover

end Block00993To01001

namespace Block01001To01009

def models : List (Nat × Rows) := [(12381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01001.rows), (12400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01002.rows), (12467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01003.rows), (12468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01004.rows), (12527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01005.rows), (13210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01006.rows), (13317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01007.rows), (13321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01008.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01008.first_cover

end Block01001To01009

namespace Block01009To01017

def models : List (Nat × Rows) := [(17815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01009.rows), (17818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01010.rows), (17822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01011.rows), (17839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01012.rows), (17846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01013.rows), (17859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01014.rows), (17861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01015.rows), (17886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01016.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01016.first_cover

end Block01009To01017

namespace Block01017To01025

def models : List (Nat × Rows) := [(17909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01017.rows), (2809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01018.rows), (3130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01019.rows), (3275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01020.rows), (3785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01021.rows), (4904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01022.rows), (5258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01023.rows), (5612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01024.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01024.first_cover

end Block01017To01025

namespace Block01025To01033

def models : List (Nat × Rows) := [(5798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01025.rows), (6138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01026.rows), (6144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01027.rows), (6176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01028.rows), (6211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01029.rows), (6215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01030.rows), (6250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01031.rows), (6429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01032.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01032.first_cover

end Block01025To01033

namespace Block01033To01041

def models : List (Nat × Rows) := [(6486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01033.rows), (6987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01034.rows), (7178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01035.rows), (7715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01036.rows), (7865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01037.rows), (10435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01038.rows), (11771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01039.rows), (11892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01040.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01040.first_cover

end Block01033To01041


def models : List (Nat × Rows) := (((Block00977To00985.models ++ Block00985To00993.models) ++ (Block00993To01001.models ++ Block01001To01009.models)) ++ ((Block01009To01017.models ++ Block01017To01025.models) ++ (Block01025To01033.models ++ Block01033To01041.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block00977To00985.indexed_dispositions Block00985To00993.indexed_dispositions) (DispositionBank.append Block00993To01001.indexed_dispositions Block01001To01009.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01009To01017.indexed_dispositions Block01017To01025.indexed_dispositions) (DispositionBank.append Block01025To01033.indexed_dispositions Block01033To01041.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks00977To01041
