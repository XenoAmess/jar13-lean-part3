module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11667To11679
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11679To11691
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11691To11703
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11703To11715
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11715To11727
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11727To11739
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11739To11751
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11751To11763
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11763To11775
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11775To11787
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11787To11799
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11799To11811
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11811To11823
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11823To11835
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11835To11847
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11847To11859
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11859To11871
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11871To11883
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11883To11895
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11895To11907
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11907To11919
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11919To11931
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11931To11943
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11943To11955
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11955To11967
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11967To11979
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11979To11991
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11991To12003
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12003To12015
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12015To12027
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12027To12039
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12039To12051
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12051To12063
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12063To12075
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12075To12087
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12087To12099
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12099To12111
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12111To12123
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12123To12135
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12135To12147
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12147To12159
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12159To12171
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12171To12179

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover11667To12179

namespace Group000

def models : List (Nat × Rows) := [(5447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11667.rows), (5448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11668.rows), (5456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11669.rows), (5464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11670.rows), (5469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11671.rows), (5580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11672.rows), (5585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11673.rows), (5599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11674.rows), (5601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11675.rows), (5621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11676.rows), (5623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11677.rows), (5649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11678.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11678.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(5790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11679.rows), (5792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11680.rows), (5794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11681.rows), (5859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11682.rows), (5979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11683.rows), (7081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11684.rows), (7427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11685.rows), (8189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11686.rows), (10547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11687.rows), (11123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11688.rows), (13255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11689.rows), (13303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11690.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11690.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(14036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11691.rows), (17387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11692.rows), (17399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11693.rows), (17446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11694.rows), (18008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11695.rows), (18100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11696.rows), (18110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11697.rows), (3440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11698.rows), (4780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11699.rows), (4913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11700.rows), (5066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11701.rows), (5151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11702.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11702.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(5325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11703.rows), (5341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11704.rows), (5369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11705.rows), (5473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11706.rows), (5475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11707.rows), (5617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11708.rows), (5642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11709.rows), (5671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11710.rows), (5755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11711.rows), (5757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11712.rows), (6523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11713.rows), (6558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11714.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11714.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(7056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11715.rows), (7389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11716.rows), (7627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11717.rows), (11290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11718.rows), (11511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11719.rows), (11563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11720.rows), (11603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11721.rows), (11913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11722.rows), (12032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11723.rows), (12034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11724.rows), (12063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11725.rows), (12082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11726.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11726.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(12106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11727.rows), (12121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11728.rows), (12139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11729.rows), (12164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11730.rows), (12167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11731.rows), (12168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11732.rows), (12361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11733.rows), (12362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11734.rows), (12407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11735.rows), (12471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11736.rows), (12476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11737.rows), (12483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11738.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11738.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(12484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11739.rows), (12486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11740.rows), (12529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11741.rows), (12530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11742.rows), (13878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11743.rows), (13902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11744.rows), (14021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11745.rows), (14031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11746.rows), (16598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11747.rows), (17424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11748.rows), (4166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11749.rows), (5493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11750.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11750.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(5697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11751.rows), (5734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11752.rows), (6043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11753.rows), (6993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11754.rows), (6998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11755.rows), (11943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11756.rows), (12003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11757.rows), (12085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11758.rows), (12209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11759.rows), (12211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11760.rows), (12215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11761.rows), (12216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11762.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11762.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(12232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11763.rows), (12233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11764.rows), (12234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11765.rows), (12353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11766.rows), (12355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11767.rows), (12405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11768.rows), (12442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11769.rows), (12608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11770.rows), (12610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11771.rows), (13719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11772.rows), (17007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11773.rows), (17009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11774.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11774.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(17315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11775.rows), (9146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11776.rows), (5431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11777.rows), (2868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11778.rows), (3033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11779.rows), (3183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11780.rows), (3028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11781.rows), (15158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11782.rows), (3040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11783.rows), (11469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11784.rows), (11932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11785.rows), (11933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11786.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11786.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(12298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11787.rows), (12305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11788.rows), (12307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11789.rows), (6557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11790.rows), (16108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11791.rows), (17976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11792.rows), (17993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11793.rows), (18090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11794.rows), (18098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11795.rows), (18109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11796.rows), (17984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11797.rows), (3643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11798.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11798.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(2872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11799.rows), (2873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11800.rows), (2901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11801.rows), (3474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11802.rows), (4139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11803.rows), (2896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11804.rows), (17434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11805.rows), (6216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11806.rows), (4418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11807.rows), (4424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11808.rows), (6248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11809.rows), (6258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11810.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11810.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(5837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11811.rows), (17889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11812.rows), (11538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11813.rows), (4428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11814.rows), (4430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11815.rows), (4442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11816.rows), (4546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11817.rows), (4553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11818.rows), (6240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11819.rows), (3939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11820.rows), (3982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11821.rows), (4082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11822.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11822.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(7980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11823.rows), (2380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11824.rows), (2374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11825.rows), (2449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11826.rows), (3335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11827.rows), (4195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11828.rows), (2470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11829.rows), (7311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11830.rows), (4448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11831.rows), (13309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11832.rows), (4526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11833.rows), (5961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11834.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11834.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(4459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11835.rows), (5393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11836.rows), (12302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11837.rows), (5087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11838.rows), (8734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11839.rows), (2925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11840.rows), (4347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11841.rows), (2915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11842.rows), (3004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11843.rows), (5891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11844.rows), (7187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11845.rows), (7428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11846.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11846.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(7498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11847.rows), (7551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11848.rows), (7561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11849.rows), (7883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11850.rows), (6923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11851.rows), (7900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11852.rows), (6979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11853.rows), (17170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11854.rows), (6401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11855.rows), (6403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11856.rows), (3704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11857.rows), (4192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11858.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11858.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(4385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11859.rows), (3521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11860.rows), (7898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11861.rows), (11200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11862.rows), (2733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11863.rows), (2715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11864.rows), (9361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11865.rows), (11413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11866.rows), (4439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11867.rows), (1731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11868.rows), (3900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11869.rows), (3827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11870.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11870.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(4045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11871.rows), (4189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11872.rows), (4407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11873.rows), (6236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11874.rows), (3786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11875.rows), (17420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11876.rows), (12536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11877.rows), (12056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11878.rows), (5665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11879.rows), (4833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11880.rows), (11999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11881.rows), (3852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11882.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11882.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(4336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11883.rows), (3700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11884.rows), (6212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11885.rows), (3044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11886.rows), (3522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11887.rows), (3826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11888.rows), (3967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11889.rows), (3990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11890.rows), (4089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11891.rows), (4275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11892.rows), (4278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11893.rows), (4453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11894.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11894.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(4531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11895.rows), (4532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11896.rows), (4543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11897.rows), (4556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11898.rows), (6243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11899.rows), (6244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11900.rows), (6257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11901.rows), (17995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11902.rows), (1817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11903.rows), (2751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11904.rows), (2935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11905.rows), (3932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11906.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11906.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(4004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11907.rows), (4088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11908.rows), (4163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11909.rows), (4298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11910.rows), (4354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11911.rows), (4489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11912.rows), (4504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11913.rows), (4529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11914.rows), (4594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11915.rows), (6283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11916.rows), (8799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11917.rows), (4674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11918.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11918.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(5110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11919.rows), (5831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11920.rows), (7294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11921.rows), (7385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11922.rows), (11037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11923.rows), (11061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11924.rows), (11092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11925.rows), (11100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11926.rows), (11169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11927.rows), (11173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11928.rows), (11188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11929.rows), (11212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11930.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11930.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(11215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11931.rows), (11225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11932.rows), (11259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11933.rows), (11267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11934.rows), (11327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11935.rows), (11331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11936.rows), (11364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11937.rows), (11367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11938.rows), (11402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11939.rows), (11404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11940.rows), (11411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11941.rows), (11412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11942.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11942.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(11646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11943.rows), (13289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11944.rows), (17266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11945.rows), (1809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11946.rows), (4254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11947.rows), (4455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11948.rows), (7310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11949.rows), (7938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11950.rows), (11346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11951.rows), (18222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11952.rows), (11948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11953.rows), (11950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11954.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11954.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(12054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11955.rows), (4288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11956.rows), (4552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11957.rows), (3822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11958.rows), (4269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11959.rows), (4539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11960.rows), (4585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11961.rows), (17166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11962.rows), (16796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11963.rows), (2107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11964.rows), (2352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11965.rows), (4560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11966.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11966.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(6290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11967.rows), (2465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11968.rows), (2474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11969.rows), (4617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11970.rows), (9886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11971.rows), (3294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11972.rows), (3469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11973.rows), (3702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11974.rows), (3946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11975.rows), (3976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11976.rows), (4528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11977.rows), (6181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11978.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11978.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(8455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11979.rows), (10826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11980.rows), (1768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11981.rows), (2898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11982.rows), (3439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11983.rows), (3845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11984.rows), (13522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11985.rows), (17246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11986.rows), (4752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11987.rows), (5298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11988.rows), (5563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11989.rows), (5770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11990.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11990.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(7188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11991.rows), (7219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11992.rows), (7232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11993.rows), (7454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11994.rows), (7461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11995.rows), (10525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11996.rows), (10529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11997.rows), (10636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11998.rows), (10639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11999.rows), (10677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12000.rows), (10764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12001.rows), (10825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12002.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12002.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(11034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12003.rows), (11289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12004.rows), (13055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12005.rows), (13810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12006.rows), (13815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12007.rows), (16765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12008.rows), (17820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12009.rows), (18073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12010.rows), (18084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12011.rows), (4769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12012.rows), (7785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12013.rows), (7792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12014.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12014.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(7828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12015.rows), (7829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12016.rows), (10530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12017.rows), (11715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12018.rows), (11909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12019.rows), (12326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12020.rows), (12481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12021.rows), (12497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12022.rows), (12502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12023.rows), (12521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12024.rows), (12595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12025.rows), (12670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12026.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12026.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(13060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12027.rows), (13751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12028.rows), (14010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12029.rows), (17268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12030.rows), (1862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12031.rows), (11936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12032.rows), (12221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12033.rows), (12593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12034.rows), (12627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12035.rows), (12632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12036.rows), (12634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12037.rows), (13708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12038.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12038.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(17808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12039.rows), (15159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12040.rows), (115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12041.rows), (3645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12042.rows), (3656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12043.rows), (3858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12044.rows), (3885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12045.rows), (3278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12046.rows), (3473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12047.rows), (3638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12048.rows), (3865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12049.rows), (10716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12050.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12050.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(10823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12051.rows), (13291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12052.rows), (9457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12053.rows), (1739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12054.rows), (3141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12055.rows), (3292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12056.rows), (3613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12057.rows), (17320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12058.rows), (18033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12059.rows), (18082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12060.rows), (10845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12061.rows), (13191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12062.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12062.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(4958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12063.rows), (4962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12064.rows), (5094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12065.rows), (5173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12066.rows), (5407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12067.rows), (5409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12068.rows), (5420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12069.rows), (5562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12070.rows), (8194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12071.rows), (10498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12072.rows), (10707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12073.rows), (10712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12074.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12074.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(11114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12075.rows), (11122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12076.rows), (11214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12077.rows), (11227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12078.rows), (11366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12079.rows), (11378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12080.rows), (11410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12081.rows), (11437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12082.rows), (11632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12083.rows), (1736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12084.rows), (10849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12085.rows), (17269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12086.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12086.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(17444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12087.rows), (18029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12088.rows), (10934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12089.rows), (12667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12090.rows), (13925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12091.rows), (11881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12092.rows), (12339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12093.rows), (12419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12094.rows), (12443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12095.rows), (12461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12096.rows), (3664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12097.rows), (2667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12098.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12098.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(4152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12099.rows), (4364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12100.rows), (2653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12101.rows), (4702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12102.rows), (10633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12103.rows), (7831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12104.rows), (12588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12105.rows), (14022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12106.rows), (11927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12107.rows), (11951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12108.rows), (11952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12109.rows), (12630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12110.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12110.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(3695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12111.rows), (7676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12112.rows), (17537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12113.rows), (3711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12114.rows), (3759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12115.rows), (3788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12116.rows), (3817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12117.rows), (3886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12118.rows), (6190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12119.rows), (2880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12120.rows), (3557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12121.rows), (3572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12122.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12122.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(5745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12123.rows), (5862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12124.rows), (5880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12125.rows), (5935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12126.rows), (5977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12127.rows), (5994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12128.rows), (7234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12129.rows), (7236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12130.rows), (9988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12131.rows), (17422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12132.rows), (5749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12133.rows), (5758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12134.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12134.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(6058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12135.rows), (7807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12136.rows), (7809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12137.rows), (18009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12138.rows), (12605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12139.rows), (6228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12140.rows), (11696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12141.rows), (2881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12142.rows), (6295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12143.rows), (17890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12144.rows), (4803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12145.rows), (5225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12146.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12146.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(5922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12147.rows), (7220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12148.rows), (11728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12149.rows), (11731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12150.rows), (11823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12151.rows), (11824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12152.rows), (12897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12153.rows), (15895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12154.rows), (5366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12155.rows), (6035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12156.rows), (6848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12157.rows), (7654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12158.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12158.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(7940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12159.rows), (11734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12160.rows), (12149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12161.rows), (12184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12162.rows), (13962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12163.rows), (14046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12164.rows), (5069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12165.rows), (12218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12166.rows), (12308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12167.rows), (12371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12168.rows), (12459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12169.rows), (16749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12170.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12170.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(17260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12171.rows), (17313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12172.rows), (7814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12173.rows), (17426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12174.rows), (7946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12175.rows), (3493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12176.rows), (2756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12177.rows), (3494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12178.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12178.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover11667To12179

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
