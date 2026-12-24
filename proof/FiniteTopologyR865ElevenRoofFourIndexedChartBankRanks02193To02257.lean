module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02193To02205
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02205To02217
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02217To02229
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02229To02241
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02241To02253
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02253To02265

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02193To02257

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block02193To02201

def models : List (Nat × Rows) := [(13689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02193.rows), (13692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02194.rows), (13693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02195.rows), (13699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02196.rows), (13710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02197.rows), (13713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02198.rows), (13720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02199.rows), (13763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02200.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02200.first_cover

end Block02193To02201

namespace Block02201To02209

def models : List (Nat × Rows) := [(13797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02201.rows), (13798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02202.rows), (13806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02203.rows), (13821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02204.rows), (13828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02205.rows), (13831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02206.rows), (13833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02207.rows), (13847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02208.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02208.first_cover

end Block02201To02209

namespace Block02209To02217

def models : List (Nat × Rows) := [(13852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02209.rows), (13853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02210.rows), (13855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02211.rows), (13871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02212.rows), (13897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02213.rows), (13914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02214.rows), (13930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02215.rows), (13958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02216.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02216.first_cover

end Block02209To02217

namespace Block02217To02225

def models : List (Nat × Rows) := [(13963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02217.rows), (13991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02218.rows), (13998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02219.rows), (14025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02220.rows), (14087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02221.rows), (14122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02222.rows), (14186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02223.rows), (14403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02224.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02224.first_cover

end Block02217To02225

namespace Block02225To02233

def models : List (Nat × Rows) := [(14842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02225.rows), (14888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02226.rows), (14901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02227.rows), (15633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02228.rows), (15763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02229.rows), (15943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02230.rows), (17177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02231.rows), (17180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02232.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02232.first_cover

end Block02225To02233

namespace Block02233To02241

def models : List (Nat × Rows) := [(17188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02233.rows), (17191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02234.rows), (17222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02235.rows), (17289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02236.rows), (17368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02237.rows), (17406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02238.rows), (17831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02239.rows), (17980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02240.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02240.first_cover

end Block02233To02241

namespace Block02241To02249

def models : List (Nat × Rows) := [(18002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02241.rows), (18003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02242.rows), (18058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02243.rows), (18079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02244.rows), (18091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02245.rows), (18117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02246.rows), (18131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02247.rows), (18200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02248.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02248.first_cover

end Block02241To02249

namespace Block02249To02257

def models : List (Nat × Rows) := [(18212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02249.rows), (18236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02250.rows), (46, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02251.rows), (47, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02252.rows), (117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02253.rows), (132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02254.rows), (137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02255.rows), (138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02256.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02256.first_cover

end Block02249To02257


def models : List (Nat × Rows) := (((Block02193To02201.models ++ Block02201To02209.models) ++ (Block02209To02217.models ++ Block02217To02225.models)) ++ ((Block02225To02233.models ++ Block02233To02241.models) ++ (Block02241To02249.models ++ Block02249To02257.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block02193To02201.indexed_dispositions Block02201To02209.indexed_dispositions) (DispositionBank.append Block02209To02217.indexed_dispositions Block02217To02225.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block02225To02233.indexed_dispositions Block02233To02241.indexed_dispositions) (DispositionBank.append Block02241To02249.indexed_dispositions Block02249To02257.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks02193To02257
