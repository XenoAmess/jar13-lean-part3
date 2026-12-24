module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17760To17772
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17772To17784
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17784To17796
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17796To17808
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17808To17820
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17820To17832
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17832To17844
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17844To17856
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17856To17868
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17868To17880
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17880To17892
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17892To17904
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17904To17916
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17916To17928
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17928To17940
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17940To17952
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17952To17964
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17964To17976
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17976To17988
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17988To18000
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18000To18012
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18012To18024
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18024To18036
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18036To18048
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18048To18060
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18060To18072
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18072To18084
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18084To18096
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18096To18108
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18108To18120
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18120To18132
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18132To18144
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18144To18156
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18156To18168
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18168To18180
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18180To18192
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18192To18204
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt18204To18212

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover17760To18212

namespace Group000

def models : List (Nat × Rows) := [(15338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17760.rows), (16158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17761.rows), (16494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17762.rows), (17798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17763.rows), (16887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17764.rows), (18376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17765.rows), (15060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17766.rows), (16947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17767.rows), (15605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17768.rows), (6339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17769.rows), (15674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17770.rows), (16918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17771.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17771.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(16541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17772.rows), (18672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17773.rows), (15214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17774.rows), (10088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17775.rows), (18432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17776.rows), (8916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17777.rows), (13088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17778.rows), (18356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17779.rows), (18351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17780.rows), (18870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17781.rows), (17498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17782.rows), (18453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17783.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17783.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(17767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17784.rows), (15257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17785.rows), (16215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17786.rows), (15314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17787.rows), (9430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17788.rows), (15180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17789.rows), (17276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17790.rows), (18530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17791.rows), (17605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17792.rows), (10206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17793.rows), (16483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17794.rows), (18540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17795.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17795.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(18424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17796.rows), (8130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17797.rows), (18278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17798.rows), (16002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17799.rows), (15706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17800.rows), (16782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17801.rows), (16979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17802.rows), (18363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17803.rows), (18783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17804.rows), (10147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17805.rows), (16711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17806.rows), (16792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17807.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17807.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(16913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17808.rows), (16984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17809.rows), (16220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17810.rows), (18395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17811.rows), (16266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17812.rows), (17609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17813.rows), (10083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17814.rows), (16743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17815.rows), (15420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17816.rows), (18551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17817.rows), (16921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17818.rows), (14076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17819.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17819.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(18465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17820.rows), (18564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17821.rows), (16188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17822.rows), (14636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17823.rows), (16549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17824.rows), (17621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17825.rows), (16547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17826.rows), (10100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17827.rows), (17111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17828.rows), (15506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17829.rows), (14750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17830.rows), (16986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17831.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17831.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(16383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17832.rows), (17273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17833.rows), (17651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17834.rows), (15253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17835.rows), (17738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17836.rows), (17749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17837.rows), (15553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17838.rows), (17082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17839.rows), (18342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17840.rows), (17623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17841.rows), (18245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17842.rows), (15281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17843.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17843.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(15513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17844.rows), (17045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17845.rows), (18782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17846.rows), (17794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17847.rows), (18585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17848.rows), (18806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17849.rows), (18461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17850.rows), (15498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17851.rows), (16073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17852.rows), (16130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17853.rows), (16555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17854.rows), (18472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17855.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17855.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(13078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17856.rows), (18451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17857.rows), (10084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17858.rows), (15520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17859.rows), (15510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17860.rows), (15516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17861.rows), (17733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17862.rows), (15265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17863.rows), (16269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17864.rows), (13071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17865.rows), (16560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17866.rows), (16476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17867.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17867.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(16526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17868.rows), (15333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17869.rows), (17607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17870.rows), (16457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17871.rows), (17497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17872.rows), (16980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17873.rows), (15192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17874.rows), (9058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17875.rows), (9061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17876.rows), (15526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17877.rows), (15532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17878.rows), (16499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17879.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17879.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(16234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17880.rows), (16221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17881.rows), (16916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17882.rows), (17078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17883.rows), (10210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17884.rows), (16929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17885.rows), (18406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17886.rows), (17094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17887.rows), (18763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17888.rows), (18400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17889.rows), (15637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17890.rows), (18488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17891.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17891.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(15645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17892.rows), (16949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17893.rows), (17115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17894.rows), (16853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17895.rows), (15239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17896.rows), (15531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17897.rows), (15455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17898.rows), (15466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17899.rows), (16954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17900.rows), (15521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17901.rows), (15169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17902.rows), (17652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17903.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17903.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(10166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17904.rows), (15698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17905.rows), (10142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17906.rows), (16467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17907.rows), (18486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17908.rows), (10130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17909.rows), (18397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17910.rows), (18401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17911.rows), (16491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17912.rows), (18579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17913.rows), (17476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17914.rows), (16525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17915.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17915.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(16867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17916.rows), (13128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17917.rows), (18396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17918.rows), (10056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17919.rows), (16965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17920.rows), (16983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17921.rows), (18907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17922.rows), (16978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17923.rows), (18501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17924.rows), (17602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17925.rows), (17622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17926.rows), (18425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17927.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17927.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(13068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17928.rows), (17598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17929.rows), (10093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17930.rows), (15522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17931.rows), (15524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17932.rows), (15528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17933.rows), (15530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17934.rows), (18370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17935.rows), (18337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17936.rows), (10045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17937.rows), (15168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17938.rows), (16042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17939.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17939.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(16093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17940.rows), (16116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17941.rows), (16141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17942.rows), (16950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17943.rows), (18321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17944.rows), (18202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17945.rows), (18799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17946.rows), (17454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17947.rows), (18391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17948.rows), (17741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17949.rows), (18754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17950.rows), (15231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17951.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17951.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(18789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17952.rows), (16911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17953.rows), (18751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17954.rows), (18455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17955.rows), (17802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17956.rows), (15225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17957.rows), (14468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17958.rows), (15579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17959.rows), (18434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17960.rows), (17740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17961.rows), (15202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17962.rows), (18471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17963.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17963.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(16938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17964.rows), (17679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17965.rows), (15179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17966.rows), (15322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17967.rows), (15772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17968.rows), (18382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17969.rows), (18318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17970.rows), (10046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17971.rows), (16473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17972.rows), (18525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17973.rows), (18704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17974.rows), (18800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17975.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17975.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(10106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17976.rows), (15181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17977.rows), (16242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17978.rows), (16879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17979.rows), (17541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17980.rows), (10159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17981.rows), (10167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17982.rows), (18477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17983.rows), (10138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17984.rows), (18790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17985.rows), (10180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17986.rows), (14084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17987.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17987.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(18550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17988.rows), (17538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17989.rows), (15496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17990.rows), (15500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17991.rows), (18777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17992.rows), (17101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17993.rows), (15575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17994.rows), (15525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17995.rows), (16233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17996.rows), (17075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17997.rows), (18809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17998.rows), (8122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17999.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17999.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(10085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18000.rows), (10086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18001.rows), (16207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18002.rows), (16249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18003.rows), (16254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18004.rows), (16256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18005.rows), (18913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18006.rows), (18890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18007.rows), (16527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18008.rows), (17495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18009.rows), (17057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18010.rows), (10153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18011.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18011.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(10154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18012.rows), (16985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18013.rows), (16928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18014.rows), (16987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18015.rows), (15288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18016.rows), (8886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18017.rows), (18775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18018.rows), (18463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18019.rows), (18467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18020.rows), (15494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18021.rows), (17801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18022.rows), (17071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18023.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18023.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(17731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18024.rows), (18519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18025.rows), (17792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18026.rows), (18776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18027.rows), (16520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18028.rows), (18367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18029.rows), (16927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18030.rows), (18374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18031.rows), (16787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18032.rows), (16096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18033.rows), (16144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18034.rows), (10176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18035.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18035.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(16248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18036.rows), (18796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18037.rows), (18385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18038.rows), (18563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18039.rows), (16940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18040.rows), (16539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18041.rows), (15505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18042.rows), (15493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18043.rows), (16894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18044.rows), (10057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18045.rows), (17620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18046.rows), (17787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18047.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18047.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(10158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18048.rows), (18482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18049.rows), (16883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18050.rows), (18359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18051.rows), (15490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18052.rows), (16474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18053.rows), (10101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18054.rows), (18470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18055.rows), (16257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18056.rows), (18457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18057.rows), (18786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18058.rows), (16780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18059.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18059.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(16710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18060.rows), (15489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18061.rows), (18887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18062.rows), (16488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18063.rows), (18758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18064.rows), (17634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18065.rows), (10053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18066.rows), (18516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18067.rows), (10097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18068.rows), (18744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18069.rows), (16164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18070.rows), (16942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18071.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18071.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(18460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18072.rows), (18788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18073.rows), (15640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18074.rows), (18757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18075.rows), (16623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18076.rows), (10117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18077.rows), (17026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18078.rows), (10114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18079.rows), (18362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18080.rows), (18893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18081.rows), (16252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18082.rows), (15499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18083.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18083.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(17013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18084.rows), (18795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18085.rows), (10107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18086.rows), (16253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18087.rows), (10054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18088.rows), (16870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18089.rows), (10187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18090.rows), (18520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18091.rows), (16946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18092.rows), (17739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18093.rows), (18393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18094.rows), (16923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18095.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18095.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(18928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18096.rows), (18927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18097.rows), (16448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18098.rows), (15503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18099.rows), (15166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18100.rows), (16890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18101.rows), (18597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18102.rows), (17654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18103.rows), (15738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18104.rows), (18474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18105.rows), (16865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18106.rows), (18670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18107.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18107.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(18464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18108.rows), (18469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18109.rows), (16161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18110.rows), (18923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18111.rows), (15177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18112.rows), (15623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18113.rows), (18792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18114.rows), (10077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18115.rows), (18787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18116.rows), (18358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18117.rows), (16565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18118.rows), (18513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18119.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18119.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(18535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18120.rows), (10094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18121.rows), (16864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18122.rows), (16866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18123.rows), (16469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18124.rows), (18803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18125.rows), (18478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18126.rows), (16937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18127.rows), (17788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18128.rows), (15167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18129.rows), (16523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18130.rows), (16930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18131.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18131.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(17737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18132.rows), (17649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18133.rows), (18521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18134.rows), (16991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18135.rows), (15538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18136.rows), (15504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18137.rows), (17134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18138.rows), (18926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18139.rows), (17008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18140.rows), (17614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18141.rows), (18808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18142.rows), (10076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18143.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18143.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(16530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18144.rows), (15617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18145.rows), (18912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18146.rows), (16255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18147.rows), (18884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18148.rows), (18859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18149.rows), (10055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18150.rows), (18366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18151.rows), (18742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18152.rows), (18518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18153.rows), (18392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18154.rows), (10174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18155.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18155.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(10185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18156.rows), (16889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18157.rows), (18483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18158.rows), (15523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18159.rows), (15527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18160.rows), (15517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18161.rows), (15529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18162.rows), (15483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18163.rows), (18867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18164.rows), (17799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18165.rows), (15501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18166.rows), (10111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18167.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18167.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(16901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18168.rows), (16941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18169.rows), (10071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18170.rows), (16904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18171.rows), (10068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18172.rows), (16989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18173.rows), (16251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18174.rows), (10170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18175.rows), (16925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18176.rows), (16999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18177.rows), (16895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18178.rows), (17133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18179.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18179.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(10112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18180.rows), (17080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18181.rows), (16990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18182.rows), (16992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18183.rows), (18468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18184.rows), (18475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18185.rows), (18888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18186.rows), (10074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18187.rows), (17611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18188.rows), (17135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18189.rows), (18772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18190.rows), (18898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18191.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18191.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(18905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18192.rows), (17000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18193.rows), (17002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18194.rows), (10047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18195.rows), (16876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18196.rows), (17010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18197.rows), (18466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18198.rows), (15495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18199.rows), (17001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18200.rows), (17003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18201.rows), (18889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18202.rows), (18524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18203.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18203.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(16877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18204.rows), (17006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18205.rows), (18454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18206.rows), (18456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18207.rows), (16993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18208.rows), (18882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18209.rows), (17011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18210.rows), (17128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18211.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart18211.first_cover

end Group037

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ Group003.models)) ++ ((Group004.models ++ Group005.models) ++ (Group006.models ++ (Group007.models ++ Group008.models)))) ++ (((Group009.models ++ Group010.models) ++ (Group011.models ++ (Group012.models ++ Group013.models))) ++ ((Group014.models ++ Group015.models) ++ (Group016.models ++ (Group017.models ++ Group018.models))))) ++ ((((Group019.models ++ Group020.models) ++ (Group021.models ++ Group022.models)) ++ ((Group023.models ++ Group024.models) ++ (Group025.models ++ (Group026.models ++ Group027.models)))) ++ (((Group028.models ++ Group029.models) ++ (Group030.models ++ (Group031.models ++ Group032.models))) ++ ((Group033.models ++ Group034.models) ++ (Group035.models ++ (Group036.models ++ Group037.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions Group003.dispositions)) (DispositionBank.append (DispositionBank.append Group004.dispositions Group005.dispositions) (DispositionBank.append Group006.dispositions (DispositionBank.append Group007.dispositions Group008.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group009.dispositions Group010.dispositions) (DispositionBank.append Group011.dispositions (DispositionBank.append Group012.dispositions Group013.dispositions))) (DispositionBank.append (DispositionBank.append Group014.dispositions Group015.dispositions) (DispositionBank.append Group016.dispositions (DispositionBank.append Group017.dispositions Group018.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group019.dispositions Group020.dispositions) (DispositionBank.append Group021.dispositions Group022.dispositions)) (DispositionBank.append (DispositionBank.append Group023.dispositions Group024.dispositions) (DispositionBank.append Group025.dispositions (DispositionBank.append Group026.dispositions Group027.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group028.dispositions Group029.dispositions) (DispositionBank.append Group030.dispositions (DispositionBank.append Group031.dispositions Group032.dispositions))) (DispositionBank.append (DispositionBank.append Group033.dispositions Group034.dispositions) (DispositionBank.append Group035.dispositions (DispositionBank.append Group036.dispositions Group037.dispositions))))))

theorem count : models.length = 452 := rfl

#print axioms complete
#print axioms count
end RankedCover17760To18212

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
