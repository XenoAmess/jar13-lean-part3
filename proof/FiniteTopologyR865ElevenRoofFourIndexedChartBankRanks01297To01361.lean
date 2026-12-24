module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01297To01309
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01309To01321
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01321To01333
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01333To01345
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01345To01357
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01357To01369

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01297To01361

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01297To01305

def models : List (Nat × Rows) := [(3625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01297.rows), (2701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01298.rows), (2724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01299.rows), (2747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01300.rows), (2817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01301.rows), (2986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01302.rows), (2987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01303.rows), (2994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01304.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01304.first_cover

end Block01297To01305

namespace Block01305To01313

def models : List (Nat × Rows) := [(3001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01305.rows), (3098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01306.rows), (3101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01307.rows), (3113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01308.rows), (3126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01309.rows), (3129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01310.rows), (3134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01311.rows), (3262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01312.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01312.first_cover

end Block01305To01313

namespace Block01313To01321

def models : List (Nat × Rows) := [(3268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01313.rows), (3269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01314.rows), (3271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01315.rows), (3274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01316.rows), (3279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01317.rows), (3280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01318.rows), (3286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01319.rows), (3382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01320.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01320.first_cover

end Block01313To01321

namespace Block01321To01329

def models : List (Nat × Rows) := [(3384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01321.rows), (3387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01322.rows), (3391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01323.rows), (3449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01324.rows), (3451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01325.rows), (3459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01326.rows), (3472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01327.rows), (3610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01328.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01328.first_cover

end Block01321To01329

namespace Block01329To01337

def models : List (Nat × Rows) := [(3620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01329.rows), (3621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01330.rows), (3626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01331.rows), (3636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01332.rows), (3640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01333.rows), (3641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01334.rows), (3652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01335.rows), (3658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01336.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01336.first_cover

end Block01329To01337

namespace Block01337To01345

def models : List (Nat × Rows) := [(3666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01337.rows), (3854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01338.rows), (3855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01339.rows), (3857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01340.rows), (3881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01341.rows), (4135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01342.rows), (4136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01343.rows), (4151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01344.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01344.first_cover

end Block01337To01345

namespace Block01345To01353

def models : List (Nat × Rows) := [(4340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01345.rows), (4341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01346.rows), (4356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01347.rows), (4363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01348.rows), (4700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01349.rows), (4826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01350.rows), (4939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01351.rows), (4947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01352.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01352.first_cover

end Block01345To01353

namespace Block01353To01361

def models : List (Nat × Rows) := [(4951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01353.rows), (5050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01354.rows), (5086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01355.rows), (5089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01356.rows), (5388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01357.rows), (5558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01358.rows), (5764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01359.rows), (6364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01360.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01360.first_cover

end Block01353To01361


def models : List (Nat × Rows) := (((Block01297To01305.models ++ Block01305To01313.models) ++ (Block01313To01321.models ++ Block01321To01329.models)) ++ ((Block01329To01337.models ++ Block01337To01345.models) ++ (Block01345To01353.models ++ Block01353To01361.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01297To01305.indexed_dispositions Block01305To01313.indexed_dispositions) (DispositionBank.append Block01313To01321.indexed_dispositions Block01321To01329.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01329To01337.indexed_dispositions Block01337To01345.indexed_dispositions) (DispositionBank.append Block01345To01353.indexed_dispositions Block01353To01361.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01297To01361
