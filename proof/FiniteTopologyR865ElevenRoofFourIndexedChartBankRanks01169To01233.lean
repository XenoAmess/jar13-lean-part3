module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01169To01181
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01181To01193
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01193To01205
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01205To01217
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01217To01229
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01229To01241

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01169To01233

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01169To01177

def models : List (Nat × Rows) := [(7671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01169.rows), (7686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01170.rows), (7716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01171.rows), (7720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01172.rows), (7800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01173.rows), (7844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01174.rows), (7849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01175.rows), (7858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01176.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01176.first_cover

end Block01169To01177

namespace Block01177To01185

def models : List (Nat × Rows) := [(7872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01177.rows), (7879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01178.rows), (7887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01179.rows), (7926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01180.rows), (7976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01181.rows), (7984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01182.rows), (8226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01183.rows), (8230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01184.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01184.first_cover

end Block01177To01185

namespace Block01185To01193

def models : List (Nat × Rows) := [(9464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01185.rows), (11284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01186.rows), (11467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01187.rows), (11631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01188.rows), (11889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01189.rows), (11890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01190.rows), (11918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01191.rows), (11949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01192.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01192.first_cover

end Block01185To01193

namespace Block01193To01201

def models : List (Nat × Rows) := [(11980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01193.rows), (11989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01194.rows), (11993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01195.rows), (12001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01196.rows), (12057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01197.rows), (12071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01198.rows), (12079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01199.rows), (12080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01200.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01200.first_cover

end Block01193To01201

namespace Block01201To01209

def models : List (Nat × Rows) := [(12089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01201.rows), (12118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01202.rows), (12125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01203.rows), (12127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01204.rows), (12130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01205.rows), (12148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01206.rows), (12154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01207.rows), (12155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01208.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01208.first_cover

end Block01201To01209

namespace Block01209To01217

def models : List (Nat × Rows) := [(12160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01209.rows), (12161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01210.rows), (12165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01211.rows), (12181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01212.rows), (12182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01213.rows), (12195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01214.rows), (12214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01215.rows), (12239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01216.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01216.first_cover

end Block01209To01217

namespace Block01217To01225

def models : List (Nat × Rows) := [(12284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01217.rows), (12356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01218.rows), (12375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01219.rows), (12376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01220.rows), (12440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01221.rows), (12456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01222.rows), (12506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01223.rows), (12518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01224.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01224.first_cover

end Block01217To01225

namespace Block01225To01233

def models : List (Nat × Rows) := [(12614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01225.rows), (12659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01226.rows), (12669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01227.rows), (12688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01228.rows), (12721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01229.rows), (13052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01230.rows), (13199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01231.rows), (13320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01232.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01232.first_cover

end Block01225To01233


def models : List (Nat × Rows) := (((Block01169To01177.models ++ Block01177To01185.models) ++ (Block01185To01193.models ++ Block01193To01201.models)) ++ ((Block01201To01209.models ++ Block01209To01217.models) ++ (Block01217To01225.models ++ Block01225To01233.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01169To01177.indexed_dispositions Block01177To01185.indexed_dispositions) (DispositionBank.append Block01185To01193.indexed_dispositions Block01193To01201.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01201To01209.indexed_dispositions Block01209To01217.indexed_dispositions) (DispositionBank.append Block01217To01225.indexed_dispositions Block01225To01233.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01169To01233
