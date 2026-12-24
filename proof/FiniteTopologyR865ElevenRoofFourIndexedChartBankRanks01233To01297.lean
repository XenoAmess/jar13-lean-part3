module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01229To01241
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01241To01253
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01253To01265
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01265To01277
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01277To01289
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01289To01297

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01233To01297

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01233To01241

def models : List (Nat × Rows) := [(13325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01233.rows), (13506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01234.rows), (13510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01235.rows), (13513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01236.rows), (13620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01237.rows), (13660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01238.rows), (17383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01239.rows), (17814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01240.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01240.first_cover

end Block01233To01241

namespace Block01241To01249

def models : List (Nat × Rows) := [(17819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01241.rows), (17823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01242.rows), (17847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01243.rows), (17882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01244.rows), (17883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01245.rows), (17900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01246.rows), (17908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01247.rows), (3104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01248.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01248.first_cover

end Block01241To01249

namespace Block01249To01257

def models : List (Nat × Rows) := [(3123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01249.rows), (3282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01250.rows), (3296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01251.rows), (3365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01252.rows), (3628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01253.rows), (3651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01254.rows), (3667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01255.rows), (3887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01256.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01256.first_cover

end Block01249To01257

namespace Block01257To01265

def models : List (Nat × Rows) := [(4127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01257.rows), (4389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01258.rows), (4631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01259.rows), (5084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01260.rows), (5552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01261.rows), (6430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01262.rows), (6474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01263.rows), (6752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01264.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01264.first_cover

end Block01257To01265

namespace Block01265To01273

def models : List (Nat × Rows) := [(6781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01265.rows), (6956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01266.rows), (6972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01267.rows), (7402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01268.rows), (7494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01269.rows), (7548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01270.rows), (7549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01271.rows), (7855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01272.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01272.first_cover

end Block01265To01273

namespace Block01273To01281

def models : List (Nat × Rows) := [(8174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01273.rows), (8267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01274.rows), (10852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01275.rows), (11475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01276.rows), (11562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01277.rows), (11600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01278.rows), (11602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01279.rows), (11679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01280.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01280.first_cover

end Block01273To01281

namespace Block01281To01289

def models : List (Nat × Rows) := [(11899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01281.rows), (12060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01282.rows), (12177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01283.rows), (13556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01284.rows), (13581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01285.rows), (17870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01286.rows), (17898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01287.rows), (17906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01288.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01288.first_cover

end Block01281To01289

namespace Block01289To01297

def models : List (Nat × Rows) := [(17978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01289.rows), (863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01290.rows), (891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01291.rows), (1039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01292.rows), (1354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01293.rows), (1406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01294.rows), (1462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01295.rows), (1692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01296.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01296.first_cover

end Block01289To01297


def models : List (Nat × Rows) := (((Block01233To01241.models ++ Block01241To01249.models) ++ (Block01249To01257.models ++ Block01257To01265.models)) ++ ((Block01265To01273.models ++ Block01273To01281.models) ++ (Block01281To01289.models ++ Block01289To01297.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01233To01241.indexed_dispositions Block01241To01249.indexed_dispositions) (DispositionBank.append Block01249To01257.indexed_dispositions Block01257To01265.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01265To01273.indexed_dispositions Block01273To01281.indexed_dispositions) (DispositionBank.append Block01281To01289.indexed_dispositions Block01289To01297.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01233To01297
