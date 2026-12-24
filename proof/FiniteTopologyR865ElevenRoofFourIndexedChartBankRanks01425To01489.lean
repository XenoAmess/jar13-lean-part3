module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01417To01429
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01429To01441
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01441To01453
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01453To01465
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01465To01477
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01477To01489

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01425To01489

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01425To01433

def models : List (Nat × Rows) := [(7728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01425.rows), (7758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01426.rows), (7798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01427.rows), (7834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01428.rows), (7838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01429.rows), (7841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01430.rows), (7847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01431.rows), (7848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01432.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01432.first_cover

end Block01425To01433

namespace Block01433To01441

def models : List (Nat × Rows) := [(7856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01433.rows), (7857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01434.rows), (7870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01435.rows), (7873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01436.rows), (7884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01437.rows), (7899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01438.rows), (7989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01439.rows), (8224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01440.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01440.first_cover

end Block01433To01441

namespace Block01441To01449

def models : List (Nat × Rows) := [(8528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01441.rows), (8603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01442.rows), (8710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01443.rows), (8784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01444.rows), (8787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01445.rows), (9462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01446.rows), (9639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01447.rows), (9647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01448.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01448.first_cover

end Block01441To01449

namespace Block01449To01457

def models : List (Nat × Rows) := [(9699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01449.rows), (9705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01450.rows), (9893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01451.rows), (9940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01452.rows), (10016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01453.rows), (10801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01454.rows), (10810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01455.rows), (10819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01456.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01456.first_cover

end Block01449To01457

namespace Block01457To01465

def models : List (Nat × Rows) := [(10834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01457.rows), (10948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01458.rows), (10999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01459.rows), (11381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01460.rows), (11452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01461.rows), (11459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01462.rows), (11460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01463.rows), (11492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01464.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01464.first_cover

end Block01457To01465

namespace Block01465To01473

def models : List (Nat × Rows) := [(11743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01465.rows), (11891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01466.rows), (11894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01467.rows), (11898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01468.rows), (11917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01469.rows), (11981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01470.rows), (12059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01471.rows), (12078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01472.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01472.first_cover

end Block01465To01473

namespace Block01473To01481

def models : List (Nat × Rows) := [(12083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01473.rows), (12120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01474.rows), (12150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01475.rows), (12186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01476.rows), (12238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01477.rows), (12260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01478.rows), (12270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01479.rows), (12278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01480.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01480.first_cover

end Block01473To01481

namespace Block01481To01489

def models : List (Nat × Rows) := [(12323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01481.rows), (12382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01482.rows), (12393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01483.rows), (12436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01484.rows), (12490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01485.rows), (12499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01486.rows), (12520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01487.rows), (12547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01488.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01488.first_cover

end Block01481To01489


def models : List (Nat × Rows) := (((Block01425To01433.models ++ Block01433To01441.models) ++ (Block01441To01449.models ++ Block01449To01457.models)) ++ ((Block01457To01465.models ++ Block01465To01473.models) ++ (Block01473To01481.models ++ Block01481To01489.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01425To01433.indexed_dispositions Block01433To01441.indexed_dispositions) (DispositionBank.append Block01441To01449.indexed_dispositions Block01449To01457.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01457To01465.indexed_dispositions Block01465To01473.indexed_dispositions) (DispositionBank.append Block01473To01481.indexed_dispositions Block01481To01489.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01425To01489
