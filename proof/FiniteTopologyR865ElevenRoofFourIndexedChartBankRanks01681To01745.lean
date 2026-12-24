module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01681To01693
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01693To01705
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01705To01717
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01717To01729
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01729To01741
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01741To01753

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01681To01745

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01681To01689

def models : List (Nat × Rows) := [(6651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01681.rows), (6725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01682.rows), (6742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01683.rows), (6746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01684.rows), (6788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01685.rows), (6836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01686.rows), (6846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01687.rows), (6847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01688.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01688.first_cover

end Block01681To01689

namespace Block01689To01697

def models : List (Nat × Rows) := [(6853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01689.rows), (6857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01690.rows), (6968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01691.rows), (6977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01692.rows), (6990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01693.rows), (7019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01694.rows), (7080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01695.rows), (7182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01696.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01696.first_cover

end Block01689To01697

namespace Block01697To01705

def models : List (Nat × Rows) := [(7185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01697.rows), (7204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01698.rows), (7212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01699.rows), (7263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01700.rows), (7264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01701.rows), (7284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01702.rows), (7337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01703.rows), (7364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01704.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01704.first_cover

end Block01697To01705

namespace Block01705To01713

def models : List (Nat × Rows) := [(7366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01705.rows), (7403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01706.rows), (7415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01707.rows), (7425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01708.rows), (7480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01709.rows), (7485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01710.rows), (7492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01711.rows), (7575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01712.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01712.first_cover

end Block01705To01713

namespace Block01713To01721

def models : List (Nat × Rows) := [(7600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01713.rows), (7628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01714.rows), (7641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01715.rows), (7755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01716.rows), (7756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01717.rows), (7771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01718.rows), (7780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01719.rows), (7927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01720.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01720.first_cover

end Block01713To01721

namespace Block01721To01729

def models : List (Nat × Rows) := [(7928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01721.rows), (8173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01722.rows), (8192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01723.rows), (8441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01724.rows), (8526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01725.rows), (8555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01726.rows), (8577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01727.rows), (8601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01728.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01728.first_cover

end Block01721To01729

namespace Block01729To01737

def models : List (Nat × Rows) := [(8631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01729.rows), (8637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01730.rows), (8682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01731.rows), (8685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01732.rows), (8696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01733.rows), (8708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01734.rows), (8742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01735.rows), (8778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01736.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01736.first_cover

end Block01729To01737

namespace Block01737To01745

def models : List (Nat × Rows) := [(8782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01737.rows), (8796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01738.rows), (9184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01739.rows), (9273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01740.rows), (9345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01741.rows), (9347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01742.rows), (9552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01743.rows), (9638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01744.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01744.first_cover

end Block01737To01745


def models : List (Nat × Rows) := (((Block01681To01689.models ++ Block01689To01697.models) ++ (Block01697To01705.models ++ Block01705To01713.models)) ++ ((Block01713To01721.models ++ Block01721To01729.models) ++ (Block01729To01737.models ++ Block01737To01745.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01681To01689.indexed_dispositions Block01689To01697.indexed_dispositions) (DispositionBank.append Block01697To01705.indexed_dispositions Block01705To01713.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01713To01721.indexed_dispositions Block01721To01729.indexed_dispositions) (DispositionBank.append Block01729To01737.indexed_dispositions Block01737To01745.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01681To01745
