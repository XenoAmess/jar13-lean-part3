module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01037To01049
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01049To01061
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01061To01073
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01073To01085
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01085To01097
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01097To01109

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01041To01105

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01041To01049

def models : List (Nat × Rows) := [(12132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01041.rows), (12180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01042.rows), (12199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01043.rows), (13501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01044.rows), (3372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01045.rows), (7510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01046.rows), (7522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01047.rows), (1277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01048.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01048.first_cover

end Block01041To01049

namespace Block01049To01057

def models : List (Nat × Rows) := [(2707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01049.rows), (2711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01050.rows), (2713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01051.rows), (2735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01052.rows), (2744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01053.rows), (2745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01054.rows), (2806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01055.rows), (2810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01056.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01056.first_cover

end Block01049To01057

namespace Block01057To01065

def models : List (Nat × Rows) := [(2887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01057.rows), (3117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01058.rows), (3133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01059.rows), (3143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01060.rows), (3265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01061.rows), (3320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01062.rows), (3351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01063.rows), (3358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01064.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01064.first_cover

end Block01057To01065

namespace Block01065To01073

def models : List (Nat × Rows) := [(3362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01065.rows), (3367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01066.rows), (3383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01067.rows), (3389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01068.rows), (3403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01069.rows), (3462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01070.rows), (3467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01071.rows), (3476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01072.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01072.first_cover

end Block01065To01073

namespace Block01073To01081

def models : List (Nat × Rows) := [(3480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01073.rows), (3558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01074.rows), (3573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01075.rows), (3623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01076.rows), (3637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01077.rows), (3646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01078.rows), (3661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01079.rows), (3662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01080.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01080.first_cover

end Block01073To01081

namespace Block01081To01089

def models : List (Nat × Rows) := [(3663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01081.rows), (3668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01082.rows), (3751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01083.rows), (3764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01084.rows), (3782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01085.rows), (3789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01086.rows), (3792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01087.rows), (3793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01088.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01088.first_cover

end Block01081To01089

namespace Block01089To01097

def models : List (Nat × Rows) := [(3801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01089.rows), (3806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01090.rows), (3828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01091.rows), (3920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01092.rows), (3941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01093.rows), (3947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01094.rows), (3950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01095.rows), (3951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01096.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01096.first_cover

end Block01089To01097

namespace Block01097To01105

def models : List (Nat × Rows) := [(3962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01097.rows), (3964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01098.rows), (3978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01099.rows), (3995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01100.rows), (4137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01101.rows), (4141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01102.rows), (4155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01103.rows), (4342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01104.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01104.first_cover

end Block01097To01105


def models : List (Nat × Rows) := (((Block01041To01049.models ++ Block01049To01057.models) ++ (Block01057To01065.models ++ Block01065To01073.models)) ++ ((Block01073To01081.models ++ Block01081To01089.models) ++ (Block01089To01097.models ++ Block01097To01105.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01041To01049.indexed_dispositions Block01049To01057.indexed_dispositions) (DispositionBank.append Block01057To01065.indexed_dispositions Block01065To01073.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01073To01081.indexed_dispositions Block01081To01089.indexed_dispositions) (DispositionBank.append Block01089To01097.indexed_dispositions Block01097To01105.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01041To01105
