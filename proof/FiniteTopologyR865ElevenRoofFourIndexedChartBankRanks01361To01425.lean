module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01357To01369
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01369To01381
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01381To01393
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01393To01405
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01405To01417
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01417To01429

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01361To01425

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01361To01369

def models : List (Nat × Rows) := [(6415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01361.rows), (6419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01362.rows), (6422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01363.rows), (6434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01364.rows), (6496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01365.rows), (6500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01366.rows), (6531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01367.rows), (6691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01368.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01368.first_cover

end Block01361To01369

namespace Block01369To01377

def models : List (Nat × Rows) := [(6733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01369.rows), (6749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01370.rows), (6800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01371.rows), (6809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01372.rows), (6811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01373.rows), (6827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01374.rows), (6855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01375.rows), (6858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01376.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01376.first_cover

end Block01369To01377

namespace Block01377To01385

def models : List (Nat × Rows) := [(6870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01377.rows), (6881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01378.rows), (6897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01379.rows), (6902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01380.rows), (6916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01381.rows), (6925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01382.rows), (6960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01383.rows), (6963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01384.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01384.first_cover

end Block01377To01385

namespace Block01385To01393

def models : List (Nat × Rows) := [(6964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01385.rows), (6975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01386.rows), (6982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01387.rows), (6983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01388.rows), (6994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01389.rows), (7033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01390.rows), (7096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01391.rows), (7119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01392.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01392.first_cover

end Block01385To01393

namespace Block01393To01401

def models : List (Nat × Rows) := [(7174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01393.rows), (7230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01394.rows), (7239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01395.rows), (7242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01396.rows), (7243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01397.rows), (7269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01398.rows), (7270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01399.rows), (7273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01400.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01400.first_cover

end Block01393To01401

namespace Block01401To01409

def models : List (Nat × Rows) := [(7280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01401.rows), (7328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01402.rows), (7335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01403.rows), (7342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01404.rows), (7372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01405.rows), (7388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01406.rows), (7392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01407.rows), (7393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01408.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01408.first_cover

end Block01401To01409

namespace Block01409To01417

def models : List (Nat × Rows) := [(7410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01409.rows), (7418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01410.rows), (7468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01411.rows), (7471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01412.rows), (7489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01413.rows), (7507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01414.rows), (7515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01415.rows), (7532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01416.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01416.first_cover

end Block01409To01417

namespace Block01417To01425

def models : List (Nat × Rows) := [(7537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01417.rows), (7538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01418.rows), (7546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01419.rows), (7560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01420.rows), (7590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01421.rows), (7664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01422.rows), (7687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01423.rows), (7714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01424.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01424.first_cover

end Block01417To01425


def models : List (Nat × Rows) := (((Block01361To01369.models ++ Block01369To01377.models) ++ (Block01377To01385.models ++ Block01385To01393.models)) ++ ((Block01393To01401.models ++ Block01401To01409.models) ++ (Block01409To01417.models ++ Block01417To01425.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01361To01369.indexed_dispositions Block01369To01377.indexed_dispositions) (DispositionBank.append Block01377To01385.indexed_dispositions Block01385To01393.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01393To01401.indexed_dispositions Block01401To01409.indexed_dispositions) (DispositionBank.append Block01409To01417.indexed_dispositions Block01417To01425.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01361To01425
