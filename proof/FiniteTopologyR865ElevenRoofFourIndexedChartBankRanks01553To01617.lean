module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01549To01561
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01561To01573
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01573To01585
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01585To01597
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01597To01609
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt01609To01621

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01553To01617

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Block01553To01561

def models : List (Nat × Rows) := [(7177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01553.rows), (7186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01554.rows), (7194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01555.rows), (7267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01556.rows), (7395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01557.rows), (7419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01558.rows), (7436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01559.rows), (7474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01560.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01560.first_cover

end Block01553To01561

namespace Block01561To01569

def models : List (Nat × Rows) := [(7481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01561.rows), (8195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01562.rows), (8574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01563.rows), (9796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01564.rows), (9941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01565.rows), (10019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01566.rows), (10805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01567.rows), (11008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01568.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01568.first_cover

end Block01561To01569

namespace Block01569To01577

def models : List (Nat × Rows) := [(11183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01569.rows), (11947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01570.rows), (12033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01571.rows), (12040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01572.rows), (12152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01573.rows), (12157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01574.rows), (12158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01575.rows), (12170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01576.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01576.first_cover

end Block01569To01577

namespace Block01577To01585

def models : List (Nat × Rows) := [(12364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01577.rows), (12437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01578.rows), (13505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01579.rows), (13672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01580.rows), (13859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01581.rows), (14039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01582.rows), (2721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01583.rows), (2787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01584.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01584.first_cover

end Block01577To01585

namespace Block01585To01593

def models : List (Nat × Rows) := [(162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01585.rows), (173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01586.rows), (174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01587.rows), (180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01588.rows), (292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01589.rows), (307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01590.rows), (321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01591.rows), (329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01592.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01592.first_cover

end Block01585To01593

namespace Block01593To01601

def models : List (Nat × Rows) := [(357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01593.rows), (422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01594.rows), (447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01595.rows), (501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01596.rows), (569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01597.rows), (577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01598.rows), (653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01599.rows), (658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01600.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01600.first_cover

end Block01593To01601

namespace Block01601To01609

def models : List (Nat × Rows) := [(677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01601.rows), (688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01602.rows), (689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01603.rows), (705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01604.rows), (727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01605.rows), (752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01606.rows), (833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01607.rows), (849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01608.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01608.first_cover

end Block01601To01609

namespace Block01609To01617

def models : List (Nat × Rows) := [(868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01609.rows), (870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01610.rows), (995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01611.rows), (1007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01612.rows), (1054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01613.rows), (1085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01614.rows), (1149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01615.rows), (1152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01616.rows)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart01616.first_cover

end Block01609To01617


def models : List (Nat × Rows) := (((Block01553To01561.models ++ Block01561To01569.models) ++ (Block01569To01577.models ++ Block01577To01585.models)) ++ ((Block01585To01593.models ++ Block01593To01601.models) ++ (Block01601To01609.models ++ Block01609To01617.models)))

theorem indexed_dispositions : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Block01553To01561.indexed_dispositions Block01561To01569.indexed_dispositions) (DispositionBank.append Block01569To01577.indexed_dispositions Block01577To01585.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Block01585To01593.indexed_dispositions Block01593To01601.indexed_dispositions) (DispositionBank.append Block01601To01609.indexed_dispositions Block01609To01617.indexed_dispositions)))

theorem count : models.length = 64 := rfl

#print axioms indexed_dispositions
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Ranks01553To01617
