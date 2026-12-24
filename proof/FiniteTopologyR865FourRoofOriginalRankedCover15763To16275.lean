module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15763To15775
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15775To15787
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15787To15799
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15799To15811
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15811To15823
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15823To15835
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15835To15847
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15847To15859
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15859To15871
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15871To15883
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15883To15895
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15895To15907
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15907To15919
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15919To15931
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15931To15943
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15943To15955
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15955To15967
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15967To15979
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15979To15991
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15991To16003
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16003To16015
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16015To16027
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16027To16039
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16039To16051
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16051To16063
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16063To16075
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16075To16087
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16087To16099
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16099To16111
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16111To16123
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16123To16135
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16135To16147
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16147To16159
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16159To16171
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16171To16183
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16183To16195
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16195To16207
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16207To16219
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16219To16231
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16231To16243
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16243To16255
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16255To16267
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16267To16275

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover15763To16275

namespace Group000

def models : List (Nat × Rows) := [(7643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15763.rows), (7782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15764.rows), (9231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15765.rows), (8514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15766.rows), (9056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15767.rows), (9063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15768.rows), (13380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15769.rows), (2532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15770.rows), (10256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15771.rows), (10398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15772.rows), (10408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15773.rows), (10409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15774.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15774.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(10410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15775.rows), (18026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15776.rows), (10282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15777.rows), (10321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15778.rows), (10399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15779.rows), (10459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15780.rows), (11171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15781.rows), (11329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15782.rows), (16066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15783.rows), (16126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15784.rows), (18165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15785.rows), (18595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15786.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15786.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(7962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15787.rows), (17647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15788.rows), (13367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15789.rows), (13286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15790.rows), (10348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15791.rows), (9251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15792.rows), (13216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15793.rows), (9062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15794.rows), (10376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15795.rows), (10413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15796.rows), (17986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15797.rows), (8049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15798.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15798.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(8084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15799.rows), (6493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15800.rows), (13416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15801.rows), (13418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15802.rows), (13443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15803.rows), (15437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15804.rows), (14072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15805.rows), (15481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15806.rows), (13247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15807.rows), (17181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15808.rows), (9334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15809.rows), (18412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15810.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15810.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(9235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15811.rows), (10445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15812.rows), (14194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15813.rows), (15839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15814.rows), (14127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15815.rows), (14132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15816.rows), (14143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15817.rows), (18548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15818.rows), (15752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15819.rows), (15935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15820.rows), (17375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15821.rows), (6492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15822.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15822.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(18565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15823.rows), (15692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15824.rows), (13463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15825.rows), (13118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15826.rows), (13131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15827.rows), (15909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15828.rows), (10243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15829.rows), (11054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15830.rows), (11172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15831.rows), (11213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15832.rows), (11330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15833.rows), (11365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15834.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15834.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(11409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15835.rows), (15819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15836.rows), (17364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15837.rows), (14495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15838.rows), (17579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15839.rows), (6569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15840.rows), (7751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15841.rows), (17973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15842.rows), (9362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15843.rows), (15899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15844.rows), (8748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15845.rows), (11025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15846.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15846.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(6344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15847.rows), (6664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15848.rows), (13200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15849.rows), (17176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15850.rows), (9931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15851.rows), (9968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15852.rows), (18557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15853.rows), (10661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15854.rows), (17467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15855.rows), (10246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15856.rows), (6451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15857.rows), (9865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15858.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15858.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(9867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15859.rows), (13466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15860.rows), (9928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15861.rows), (10427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15862.rows), (15653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15863.rows), (9765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15864.rows), (9434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15865.rows), (9100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15866.rows), (10252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15867.rows), (9527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15868.rows), (9614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15869.rows), (17293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15870.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15870.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(13254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15871.rows), (13281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15872.rows), (14865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15873.rows), (15971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15874.rows), (17157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15875.rows), (17339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15876.rows), (13141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15877.rows), (15151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15878.rows), (10262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15879.rows), (10580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15880.rows), (10774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15881.rows), (14909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15882.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15882.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(15650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15883.rows), (15855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15884.rows), (15984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15885.rows), (17671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15886.rows), (17685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15887.rows), (6510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15888.rows), (7736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15889.rows), (17556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15890.rows), (2511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15891.rows), (13546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15892.rows), (14421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15893.rows), (9426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15894.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15894.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(17407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15895.rows), (13787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15896.rows), (13868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15897.rows), (13977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15898.rows), (14016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15899.rows), (5696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15900.rows), (13931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15901.rows), (9813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15902.rows), (9917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15903.rows), (9121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15904.rows), (13794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15905.rows), (9671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15906.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15906.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(10373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15907.rows), (10450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15908.rows), (10455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15909.rows), (9822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15910.rows), (13801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15911.rows), (9938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15912.rows), (15414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15913.rows), (14370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15914.rows), (14442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15915.rows), (14449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15916.rows), (14451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15917.rows), (15350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15918.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15918.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(9850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15919.rows), (9495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15920.rows), (13343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15921.rows), (13353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15922.rows), (8171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15923.rows), (9322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15924.rows), (9498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15925.rows), (9684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15926.rows), (15828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15927.rows), (15051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15928.rows), (15649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15929.rows), (15746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15930.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15930.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(13583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15931.rows), (17553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15932.rows), (18344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15933.rows), (11853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15934.rows), (13535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15935.rows), (13955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15936.rows), (14606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15937.rows), (17506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15938.rows), (10396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15939.rows), (10407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15940.rows), (13096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15941.rows), (13188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15942.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15942.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(15850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15943.rows), (6460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15944.rows), (17755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15945.rows), (11090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15946.rows), (16572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15947.rows), (16581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15948.rows), (15651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15949.rows), (8730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15950.rows), (9211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15951.rows), (9229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15952.rows), (9245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15953.rows), (16582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15954.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15954.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(14651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15955.rows), (8396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15956.rows), (8902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15957.rows), (8515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15958.rows), (14222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15959.rows), (6395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15960.rows), (8047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15961.rows), (8057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15962.rows), (8082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15963.rows), (8732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15964.rows), (17979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15965.rows), (13598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15966.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15966.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(14157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15967.rows), (16062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15968.rows), (10499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15969.rows), (6346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15970.rows), (6348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15971.rows), (6389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15972.rows), (8035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15973.rows), (8083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15974.rows), (14007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15975.rows), (18771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15976.rows), (8014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15977.rows), (8052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15978.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15978.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(11860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15979.rows), (8176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15980.rows), (9879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15981.rows), (9321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15982.rows), (9436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15983.rows), (14589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15984.rows), (8191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15985.rows), (13194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15986.rows), (13310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15987.rows), (14859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15988.rows), (16592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15989.rows), (8077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15990.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15990.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(12343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15991.rows), (16568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15992.rows), (18712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15993.rows), (10224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15994.rows), (10291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15995.rows), (15951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15996.rows), (14689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15997.rows), (14761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15998.rows), (15961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15999.rows), (17330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16000.rows), (17561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16001.rows), (10918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16002.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16002.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(16701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16003.rows), (14554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16004.rows), (16655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16005.rows), (10316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16006.rows), (13468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16007.rows), (9970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16008.rows), (13392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16009.rows), (13394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16010.rows), (8117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16011.rows), (10903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16012.rows), (18186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16013.rows), (18217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16014.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16014.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(16246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16015.rows), (18574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16016.rows), (7292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16017.rows), (7742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16018.rows), (12724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16019.rows), (16267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16020.rows), (18343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16021.rows), (16270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16022.rows), (15874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16023.rows), (7619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16024.rows), (15838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16025.rows), (12663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16026.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16026.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(9057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16027.rows), (9816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16028.rows), (10983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16029.rows), (12781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16030.rows), (13848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16031.rows), (11162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16032.rows), (11320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16033.rows), (9826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16034.rows), (15930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16035.rows), (14613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16036.rows), (18237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16037.rows), (17494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16038.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16038.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(18229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16039.rows), (16700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16040.rows), (10229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16041.rows), (6528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16042.rows), (15934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16043.rows), (9748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16044.rows), (9123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16045.rows), (9448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16046.rows), (9965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16047.rows), (9513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16048.rows), (15103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16049.rows), (15119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16050.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16050.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(16354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16051.rows), (13406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16052.rows), (13434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16053.rows), (9301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16054.rows), (13453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16055.rows), (14570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16056.rows), (15153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16057.rows), (15962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16058.rows), (16385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16059.rows), (18353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16060.rows), (17567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16061.rows), (17716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16062.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16062.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(18526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16063.rows), (8020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16064.rows), (8040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16065.rows), (12645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16066.rows), (14362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16067.rows), (17365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16068.rows), (14872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16069.rows), (10370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16070.rows), (10456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16071.rows), (10470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16072.rows), (14767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16073.rows), (12654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16074.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16074.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(8947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16075.rows), (4928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16076.rows), (12257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16077.rows), (8979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16078.rows), (9030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16079.rows), (9045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16080.rows), (9840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16081.rows), (9026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16082.rows), (13377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16083.rows), (9592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16084.rows), (17248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16085.rows), (18592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16086.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16086.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(9499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16087.rows), (9681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16088.rows), (17534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16089.rows), (13095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16090.rows), (13207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16091.rows), (14776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16092.rows), (14836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16093.rows), (15100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16094.rows), (15116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16095.rows), (15561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16096.rows), (15625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16097.rows), (16077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16098.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16098.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(17405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16099.rows), (10746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16100.rows), (14801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16101.rows), (15068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16102.rows), (15089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16103.rows), (15801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16104.rows), (16696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16105.rows), (17701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16106.rows), (15130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16107.rows), (16097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16108.rows), (17552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16109.rows), (17604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16110.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16110.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(12641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16111.rows), (12936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16112.rows), (13597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16113.rows), (16132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16114.rows), (17592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16115.rows), (15475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16116.rows), (14126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16117.rows), (14131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16118.rows), (14142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16119.rows), (17724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16120.rows), (9881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16121.rows), (10002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16122.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16122.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(12842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16123.rows), (14786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16124.rows), (12941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16125.rows), (13023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16126.rows), (18588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16127.rows), (9394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16128.rows), (2546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16129.rows), (14314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16130.rows), (9520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16131.rows), (13057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16132.rows), (13018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16133.rows), (18190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16134.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16134.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(18235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16135.rows), (12624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16136.rows), (10437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16137.rows), (13477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16138.rows), (10421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16139.rows), (18703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16140.rows), (7451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16141.rows), (14792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16142.rows), (15714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16143.rows), (15877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16144.rows), (7381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16145.rows), (12905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16146.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16146.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(17529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16147.rows), (18037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16148.rows), (7152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16149.rows), (7156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16150.rows), (18043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16151.rows), (18065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16152.rows), (7580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16153.rows), (7741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16154.rows), (13764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16155.rows), (12651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16156.rows), (17117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16157.rows), (18115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16158.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16158.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(10463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16159.rows), (8988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16160.rows), (9444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16161.rows), (15730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16162.rows), (14189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16163.rows), (17617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16164.rows), (9986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16165.rows), (8388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16166.rows), (9055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16167.rows), (8956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16168.rows), (16067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16169.rows), (14630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16170.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16170.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(17174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16171.rows), (14848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16172.rows), (16244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16173.rows), (9217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16174.rows), (9849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16175.rows), (9249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16176.rows), (13123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16177.rows), (13139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16178.rows), (18660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16179.rows), (13243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16180.rows), (10313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16181.rows), (10323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16182.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16182.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(10777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16183.rows), (14598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16184.rows), (14726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16185.rows), (14772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16186.rows), (10419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16187.rows), (15777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16188.rows), (17713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16189.rows), (6340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16190.rows), (10732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16191.rows), (10225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16192.rows), (16178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16193.rows), (16183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16194.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16194.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(16224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16195.rows), (13382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16196.rows), (9257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16197.rows), (9508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16198.rows), (10329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16199.rows), (15118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16200.rows), (18303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16201.rows), (18314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16202.rows), (18630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16203.rows), (13451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16204.rows), (10424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16205.rows), (10689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16206.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16206.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(14708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16207.rows), (14831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16208.rows), (15749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16209.rows), (16085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16210.rows), (15942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16211.rows), (17550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16212.rows), (18295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16213.rows), (18312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16214.rows), (7738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16215.rows), (12655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16216.rows), (18498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16217.rows), (18315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16218.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16218.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(18171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16219.rows), (15885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16220.rows), (17472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16221.rows), (18205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16222.rows), (15423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16223.rows), (15428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16224.rows), (15441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16225.rows), (15368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16226.rows), (15386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16227.rows), (15402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16228.rows), (14813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16229.rows), (14862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16230.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16230.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(17691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16231.rows), (13728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16232.rows), (16897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16233.rows), (9258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16234.rows), (11175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16235.rows), (11333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16236.rows), (10371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16237.rows), (15802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16238.rows), (9851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16239.rows), (9870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16240.rows), (9693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16241.rows), (11103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16242.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16242.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(11270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16243.rows), (14900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16244.rows), (14916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16245.rows), (15794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16246.rows), (15867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16247.rows), (17734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16248.rows), (13711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16249.rows), (8413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16250.rows), (12117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16251.rows), (12294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16252.rows), (12480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16253.rows), (12037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16254.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16254.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(12301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16255.rows), (12604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16256.rows), (13761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16257.rows), (15408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16258.rows), (13698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16259.rows), (13941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16260.rows), (16400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16261.rows), (9997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16262.rows), (17712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16263.rows), (15705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16264.rows), (15919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16265.rows), (18546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16266.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16266.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(18764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16267.rows), (14285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16268.rows), (18118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16269.rows), (13444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16270.rows), (10758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16271.rows), (14156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16272.rows), (9315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16273.rows), (14721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16274.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16274.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover15763To16275

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
