module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14739To14751
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14751To14763
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14763To14775
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14775To14787
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14787To14799
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14799To14811
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14811To14823
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14823To14835
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14835To14847
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14847To14859
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14859To14871
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14871To14883
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14883To14895
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14895To14907
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14907To14919
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14919To14931
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14931To14943
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14943To14955
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14955To14967
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14967To14979
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14979To14991
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14991To15003
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15003To15015
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15015To15027
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15027To15039
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15039To15051
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15051To15063
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15063To15075
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15075To15087
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15087To15099
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15099To15111
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15111To15123
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15123To15135
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15135To15147
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15147To15159
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15159To15171
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15171To15183
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15183To15195
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15195To15207
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15207To15219
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15219To15231
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15231To15243
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15243To15251

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover14739To15251

namespace Group000

def models : List (Nat × Rows) := [(10247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14739.rows), (14932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14740.rows), (15958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14741.rows), (17158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14742.rows), (17381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14743.rows), (17414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14744.rows), (10254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14745.rows), (10704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14746.rows), (10799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14747.rows), (14216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14748.rows), (14236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14749.rows), (17531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14750.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14750.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(17555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14751.rows), (17695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14752.rows), (17706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14753.rows), (2534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14754.rows), (12682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14755.rows), (12691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14756.rows), (17914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14757.rows), (18140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14758.rows), (14170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14759.rows), (17569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14760.rows), (13270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14761.rows), (7345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14762.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14762.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(7429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14763.rows), (17994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14764.rows), (4850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14765.rows), (17985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14766.rows), (9432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14767.rows), (9446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14768.rows), (14902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14769.rows), (13097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14770.rows), (13329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14771.rows), (8273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14772.rows), (10472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14773.rows), (11170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14774.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14774.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(11328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14775.rows), (12849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14776.rows), (12874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14777.rows), (12896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14778.rows), (13890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14779.rows), (13896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14780.rows), (13956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14781.rows), (15803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14782.rows), (17061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14783.rows), (17109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14784.rows), (15446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14785.rows), (9565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14786.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14786.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(12745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14787.rows), (13029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14788.rows), (13766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14789.rows), (13892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14790.rows), (13901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14791.rows), (13944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14792.rows), (13954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14793.rows), (15412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14794.rows), (15671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14795.rows), (2960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14796.rows), (3380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14797.rows), (6468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14798.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14798.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(12954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14799.rows), (13964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14800.rows), (9450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14801.rows), (9454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14802.rows), (4355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14803.rows), (13239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14804.rows), (9284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14805.rows), (9390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14806.rows), (18719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14807.rows), (14935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14808.rows), (13203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14809.rows), (15120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14810.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14810.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(15816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14811.rows), (15903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14812.rows), (17163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14813.rows), (18720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14814.rows), (13185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14815.rows), (13224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14816.rows), (14713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14817.rows), (18173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14818.rows), (18180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14819.rows), (10688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14820.rows), (10751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14821.rows), (10775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14822.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14822.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(17374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14823.rows), (17376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14824.rows), (17398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14825.rows), (17423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14826.rows), (17588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14827.rows), (18028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14828.rows), (18040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14829.rows), (18726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14830.rows), (6463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14831.rows), (10851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14832.rows), (11424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14833.rows), (13922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14834.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14834.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(18148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14835.rows), (18221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14836.rows), (17949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14837.rows), (17991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14838.rows), (18127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14839.rows), (18134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14840.rows), (8594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14841.rows), (8597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14842.rows), (13287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14843.rows), (17619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14844.rows), (8169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14845.rows), (8737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14846.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14846.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(10465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14847.rows), (10756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14848.rows), (15672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14849.rows), (6570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14850.rows), (10945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14851.rows), (13565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14852.rows), (13863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14853.rows), (6464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14854.rows), (13579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14855.rows), (13715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14856.rows), (18201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14857.rows), (18227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14858.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14858.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(18239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14859.rows), (18192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14860.rows), (18199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14861.rows), (4670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14862.rows), (4673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14863.rows), (7223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14864.rows), (11218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14865.rows), (11417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14866.rows), (6851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14867.rows), (7776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14868.rows), (7779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14869.rows), (7929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14870.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14870.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(13873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14871.rows), (14026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14872.rows), (17546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14873.rows), (18594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14874.rows), (4647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14875.rows), (5539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14876.rows), (8751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14877.rows), (10780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14878.rows), (17644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14879.rows), (9980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14880.rows), (2641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14881.rows), (9098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14882.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14882.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(13478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14883.rows), (15947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14884.rows), (7153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14885.rows), (6345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14886.rows), (6565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14887.rows), (8276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14888.rows), (12708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14889.rows), (13028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14890.rows), (6347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14891.rows), (12766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14892.rows), (12995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14893.rows), (16757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14894.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14894.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(16376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14895.rows), (3847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14896.rows), (13162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14897.rows), (2660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14898.rows), (8448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14899.rows), (16420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14900.rows), (5572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14901.rows), (14839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14902.rows), (17516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14903.rows), (17638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14904.rows), (11277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14905.rows), (12076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14906.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14906.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(12344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14907.rows), (18355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14908.rows), (15667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14909.rows), (9047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14910.rows), (9308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14911.rows), (9763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14912.rows), (17302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14913.rows), (10453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14914.rows), (11176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14915.rows), (11219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14916.rows), (11418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14917.rows), (15798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14918.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14918.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(17165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14919.rows), (15809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14920.rows), (17204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14921.rows), (17347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14922.rows), (17594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14923.rows), (17999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14924.rows), (9148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14925.rows), (17184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14926.rows), (17625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14927.rows), (2627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14928.rows), (13174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14929.rows), (13419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14930.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14930.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(4069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14931.rows), (15904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14932.rows), (8747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14933.rows), (13165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14934.rows), (13395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14935.rows), (10691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14936.rows), (10814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14937.rows), (7006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14938.rows), (9894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14939.rows), (8633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14940.rows), (8711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14941.rows), (8570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14942.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14942.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(8650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14943.rows), (8678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14944.rows), (8788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14945.rows), (8794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14946.rows), (8800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14947.rows), (9715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14948.rows), (4862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14949.rows), (4942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14950.rows), (4953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14951.rows), (5092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14952.rows), (14040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14953.rows), (14752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14954.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14954.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(15775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14955.rows), (16496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14956.rows), (8572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14957.rows), (16567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14958.rows), (6671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14959.rows), (6682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14960.rows), (17636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14961.rows), (9716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14962.rows), (11233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14963.rows), (14073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14964.rows), (9117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14965.rows), (13314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14966.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14966.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(8658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14967.rows), (10517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14968.rows), (10538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14969.rows), (10936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14970.rows), (6544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14971.rows), (10926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14972.rows), (16086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14973.rows), (16741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14974.rows), (17371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14975.rows), (2764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14976.rows), (14918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14977.rows), (9690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14978.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14978.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(9318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14979.rows), (7315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14980.rows), (7644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14981.rows), (7801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14982.rows), (8159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14983.rows), (8178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14984.rows), (8184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14985.rows), (6341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14986.rows), (15319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14987.rows), (13198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14988.rows), (4860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14989.rows), (15893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14990.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14990.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(15973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14991.rows), (15987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14992.rows), (11110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14993.rows), (10001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14994.rows), (10000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14995.rows), (17058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14996.rows), (4930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14997.rows), (8138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14998.rows), (15977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14999.rows), (15990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15000.rows), (11882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15001.rows), (9779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15002.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15002.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(9863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15003.rows), (2648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15004.rows), (18632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15005.rows), (14869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15006.rows), (9412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15007.rows), (10013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15008.rows), (13184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15009.rows), (13217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15010.rows), (18635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15011.rows), (18645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15012.rows), (18656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15013.rows), (18663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15014.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15014.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(18665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15015.rows), (10221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15016.rows), (10303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15017.rows), (10623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15018.rows), (10627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15019.rows), (10701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15020.rows), (10915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15021.rows), (12784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15022.rows), (12786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15023.rows), (12789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15024.rows), (12823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15025.rows), (13226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15026.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15026.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(13851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15027.rows), (14758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15028.rows), (14934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15029.rows), (14948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15030.rows), (15576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15031.rows), (15647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15032.rows), (15735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15033.rows), (17172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15034.rows), (17378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15035.rows), (17926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15036.rows), (17942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15037.rows), (18553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15038.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15038.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(10267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15039.rows), (10389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15040.rows), (10429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15041.rows), (10523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15042.rows), (10531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15043.rows), (10533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15044.rows), (10743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15045.rows), (11005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15046.rows), (14608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15047.rows), (14645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15048.rows), (15707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15049.rows), (17175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15050.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15050.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(17363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15051.rows), (17377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15052.rows), (17432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15053.rows), (18005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15054.rows), (18006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15055.rows), (18661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15056.rows), (4932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15057.rows), (6473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15058.rows), (6566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15059.rows), (11009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15060.rows), (11310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15061.rows), (12026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15062.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15062.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(12107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15063.rows), (12739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15064.rows), (12788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15065.rows), (12791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15066.rows), (12947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15067.rows), (18119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15068.rows), (18409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15069.rows), (11311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15070.rows), (13972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15071.rows), (18527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15072.rows), (18658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15073.rows), (5390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15074.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15074.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(14218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15075.rows), (14253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15076.rows), (9857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15077.rows), (9861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15078.rows), (9282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15079.rows), (9771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15080.rows), (9841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15081.rows), (17245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15082.rows), (9521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15083.rows), (9958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15084.rows), (9732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15085.rows), (13301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15086.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15086.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(15072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15087.rows), (15114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15088.rows), (10255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15089.rows), (10471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15090.rows), (13120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15091.rows), (17352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15092.rows), (18155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15093.rows), (10434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15094.rows), (10621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15095.rows), (11193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15096.rows), (11349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15097.rows), (15676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15098.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15098.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(15979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15099.rows), (17584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15100.rows), (18271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15101.rows), (6551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15102.rows), (11199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15103.rows), (11358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15104.rows), (11445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15105.rows), (18207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15106.rows), (18070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15107.rows), (18306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15108.rows), (3849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15109.rows), (9868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15110.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15110.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(11056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15111.rows), (13454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15112.rows), (16767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15113.rows), (14326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15114.rows), (15894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15115.rows), (7325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15116.rows), (14712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15117.rows), (7818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15118.rows), (7821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15119.rows), (11962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15120.rows), (12011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15121.rows), (2566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15122.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15122.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(17932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15123.rows), (13225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15124.rows), (13233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15125.rows), (8272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15126.rows), (10406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15127.rows), (10873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15128.rows), (13079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15129.rows), (16768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15130.rows), (14235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15131.rows), (15988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15132.rows), (17519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15133.rows), (6381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15134.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15134.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(7582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15135.rows), (10807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15136.rows), (12647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15137.rows), (12648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15138.rows), (12650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15139.rows), (12727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15140.rows), (13865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15141.rows), (6602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15142.rows), (12265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15143.rows), (12342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15144.rows), (12394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15145.rows), (12692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15146.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15146.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(13578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15147.rows), (9414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15148.rows), (11434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15149.rows), (7095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15150.rows), (6901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15151.rows), (9422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15152.rows), (8714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15153.rows), (7467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15154.rows), (7541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15155.rows), (7890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15156.rows), (7711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15157.rows), (13064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15158.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15158.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(8640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15159.rows), (9824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15160.rows), (9930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15161.rows), (7398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15162.rows), (8190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15163.rows), (11341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15164.rows), (6519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15165.rows), (6522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15166.rows), (6908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15167.rows), (7411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15168.rows), (7667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15169.rows), (13012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15170.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15170.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(13044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15171.rows), (18153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15172.rows), (12313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15173.rows), (9252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15174.rows), (7553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15175.rows), (7889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15176.rows), (7559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15177.rows), (13136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15178.rows), (10488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15179.rows), (13262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15180.rows), (13475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15181.rows), (10418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15182.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15182.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(14893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15183.rows), (14149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15184.rows), (9385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15185.rows), (9877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15186.rows), (9697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15187.rows), (10822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15188.rows), (10025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15189.rows), (7259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15190.rows), (7260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15191.rows), (7277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15192.rows), (7470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15193.rows), (10304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15194.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15194.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(14828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15195.rows), (17393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15196.rows), (17589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15197.rows), (17768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15198.rows), (18038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15199.rows), (7329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15200.rows), (7822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15201.rows), (7959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15202.rows), (8609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15203.rows), (9344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15204.rows), (2543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15205.rows), (18667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15206.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15206.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(17189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15207.rows), (7295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15208.rows), (11096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15209.rows), (11263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15210.rows), (11265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15211.rows), (11325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15212.rows), (11326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15213.rows), (11363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15214.rows), (11403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15215.rows), (15107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15216.rows), (15121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15217.rows), (3083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15218.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15218.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(10673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15219.rows), (10750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15220.rows), (14329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15221.rows), (15875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15222.rows), (18669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15223.rows), (7747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15224.rows), (7750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15225.rows), (14097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15226.rows), (13181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15227.rows), (16653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15228.rows), (15751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15229.rows), (17508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15230.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15230.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(14345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15231.rows), (4633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15232.rows), (14800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15233.rows), (16083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15234.rows), (17338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15235.rows), (14348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15236.rows), (14371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15237.rows), (14402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15238.rows), (14441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15239.rows), (14446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15240.rows), (14448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15241.rows), (6402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15242.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15242.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(6404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15243.rows), (16135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15244.rows), (6865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15245.rows), (8089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15246.rows), (13490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15247.rows), (14453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15248.rows), (17648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15249.rows), (18554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15250.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15250.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover14739To15251

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
