module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02121To02133
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02133To02145
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02145To02157
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02157To02169
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02169To02181
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02181To02193

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02129To02193

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block02129To02137

def models : List (Nat × Rows) := [(10724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02129.rows), (10770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02130.rows), (10856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02131.rows), (10880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02132.rows), (10944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02133.rows), (10946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02134.rows), (10951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02135.rows), (10982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02136.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02136.first_cover

end Block02129To02137

namespace Block02137To02145

def models : List (Nat × Rows) := [(10985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02137.rows), (10994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02138.rows), (10998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02139.rows), (11002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02140.rows), (11003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02141.rows), (11039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02142.rows), (11042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02143.rows), (11059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02144.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02144.first_cover

end Block02137To02145

namespace Block02145To02153

def models : List (Nat × Rows) := [(11135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02145.rows), (11137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02146.rows), (11139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02147.rows), (11143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02148.rows), (11144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02149.rows), (11168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02150.rows), (11181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02151.rows), (11896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02152.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02152.first_cover

end Block02145To02153

namespace Block02153To02161

def models : List (Nat × Rows) := [(11958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02153.rows), (12093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02154.rows), (12229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02155.rows), (12656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02156.rows), (12726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02157.rows), (12733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02158.rows), (12747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02159.rows), (12754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02160.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02160.first_cover

end Block02153To02161

namespace Block02161To02169

def models : List (Nat × Rows) := [(12761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02161.rows), (12764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02162.rows), (12768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02163.rows), (12855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02164.rows), (12879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02165.rows), (12899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02166.rows), (12907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02167.rows), (12918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02168.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02168.first_cover

end Block02161To02169

namespace Block02169To02177

def models : List (Nat × Rows) := [(12949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02169.rows), (12977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02170.rows), (12979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02171.rows), (12985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02172.rows), (13006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02173.rows), (13007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02174.rows), (13013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02175.rows), (13014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02176.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02176.first_cover

end Block02169To02177

namespace Block02177To02185

def models : List (Nat × Rows) := [(13019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02177.rows), (13051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02178.rows), (13053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02179.rows), (13056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02180.rows), (13058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02181.rows), (13283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02182.rows), (13355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02183.rows), (13366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02184.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02184.first_cover

end Block02177To02185

namespace Block02185To02193

def models : List (Nat × Rows) := [(13369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02185.rows), (13370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02186.rows), (13384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02187.rows), (13413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02188.rows), (13561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02189.rows), (13676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02190.rows), (13678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02191.rows), (13686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02192.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02192.first_cover

end Block02185To02193


def models : List (Nat × Rows) := (((Block02129To02137.models ++ Block02137To02145.models) ++ (Block02145To02153.models ++ Block02153To02161.models)) ++ ((Block02161To02169.models ++ Block02169To02177.models) ++ (Block02177To02185.models ++ Block02185To02193.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block02129To02137.indexed_dispositions Block02137To02145.indexed_dispositions) (DispositionBank.append Block02145To02153.indexed_dispositions Block02153To02161.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block02161To02169.indexed_dispositions Block02169To02177.indexed_dispositions) (DispositionBank.append Block02177To02185.indexed_dispositions Block02185To02193.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02129To02193
