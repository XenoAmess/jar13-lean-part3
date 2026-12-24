module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12691To12703
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12703To12715
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12715To12727
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12727To12739
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12739To12751
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12751To12763
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12763To12775
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12775To12787
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12787To12799
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12799To12811
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12811To12823
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12823To12835
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12835To12847
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12847To12859
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12859To12871
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12871To12883
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12883To12895
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12895To12907
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12907To12919
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12919To12931
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12931To12943
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12943To12955
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12955To12967
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12967To12979
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12979To12991
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12991To13003
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13003To13015
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13015To13027
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13027To13039
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13039To13051
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13051To13063
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13063To13075
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13075To13087
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13087To13099
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13099To13111
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13111To13123
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13123To13135
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13135To13147
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13147To13159
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13159To13171
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13171To13183
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13183To13195
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13195To13203

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover12691To13203

namespace Group000

def models : List (Nat × Rows) := [(12462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12691.rows), (2928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12692.rows), (9889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12693.rows), (13436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12694.rows), (9698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12695.rows), (5424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12696.rows), (10708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12697.rows), (5701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12698.rows), (9885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12699.rows), (8605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12700.rows), (9471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12701.rows), (17969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12702.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12702.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(13403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12703.rows), (17183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12704.rows), (17428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12705.rows), (5417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12706.rows), (8270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12707.rows), (8745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12708.rows), (10680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12709.rows), (10711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12710.rows), (10755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12711.rows), (10920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12712.rows), (10987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12713.rows), (11465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12714.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12714.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(12873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12715.rows), (17227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12716.rows), (17379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12717.rows), (17429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12718.rows), (10784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12719.rows), (10848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12720.rows), (17888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12721.rows), (5048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12722.rows), (6935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12723.rows), (7014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12724.rows), (7606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12725.rows), (10942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12726.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12726.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(11473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12727.rows), (12202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12728.rows), (12385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12729.rows), (12519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12730.rows), (4625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12731.rows), (12262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12732.rows), (12388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12733.rows), (12389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12734.rows), (17272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12735.rows), (3318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12736.rows), (3674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12737.rows), (3720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12738.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12738.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(10847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12739.rows), (7769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12740.rows), (2871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12741.rows), (3324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12742.rows), (3989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12743.rows), (4380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12744.rows), (4559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12745.rows), (3796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12746.rows), (3953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12747.rows), (4056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12748.rows), (5246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12749.rows), (5942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12750.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12750.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(6016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12751.rows), (7636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12752.rows), (6081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12753.rows), (9806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12754.rows), (9911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12755.rows), (9913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12756.rows), (9337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12757.rows), (10024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12758.rows), (10027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12759.rows), (13251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12760.rows), (13331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12761.rows), (10585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12762.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12762.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(10917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12763.rows), (10923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12764.rows), (17957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12765.rows), (6391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12766.rows), (6594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12767.rows), (7293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12768.rows), (7744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12769.rows), (5392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12770.rows), (11938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12771.rows), (2905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12772.rows), (3630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12773.rows), (4146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12774.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12774.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(4132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12775.rows), (5283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12776.rows), (2802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12777.rows), (3965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12778.rows), (3986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12779.rows), (3997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12780.rows), (17278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12781.rows), (5438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12782.rows), (4016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12783.rows), (17144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12784.rows), (5497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12785.rows), (17295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12786.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12786.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(17319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12787.rows), (5920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12788.rows), (9695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12789.rows), (11128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12790.rows), (6055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12791.rows), (2801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12792.rows), (2804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12793.rows), (13294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12794.rows), (2782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12795.rows), (4708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12796.rows), (4711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12797.rows), (10632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12798.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12798.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(6757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12799.rows), (3880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12800.rows), (17267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12801.rows), (11406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12802.rows), (11414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12803.rows), (10604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12804.rows), (3868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12805.rows), (2892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12806.rows), (2907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12807.rows), (11224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12808.rows), (11285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12809.rows), (11286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12810.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12810.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(11287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12811.rows), (3388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12812.rows), (5898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12813.rows), (7199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12814.rows), (13838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12815.rows), (10546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12816.rows), (7746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12817.rows), (7749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12818.rows), (7806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12819.rows), (7951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12820.rows), (12559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12821.rows), (12560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12822.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12822.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(13866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12823.rows), (12244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12824.rows), (13717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12825.rows), (15884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12826.rows), (16763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12827.rows), (9418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12828.rows), (9914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12829.rows), (13232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12830.rows), (9456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12831.rows), (9458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12832.rows), (10550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12833.rows), (12978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12834.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12834.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(17321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12835.rows), (17359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12836.rows), (12890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12837.rows), (12983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12838.rows), (13899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12839.rows), (14001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12840.rows), (12968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12841.rows), (12986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12842.rows), (8231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12843.rows), (4832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12844.rows), (10020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12845.rows), (10535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12846.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12846.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(6589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12847.rows), (12906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12848.rows), (12921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12849.rows), (13981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12850.rows), (13984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12851.rows), (4893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12852.rows), (15133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12853.rows), (16098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12854.rows), (16148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12855.rows), (16151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12856.rows), (10493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12857.rows), (10703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12858.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12858.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(13035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12859.rows), (3677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12860.rows), (4760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12861.rows), (4761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12862.rows), (4772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12863.rows), (4767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12864.rows), (12287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12865.rows), (12275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12866.rows), (10431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12867.rows), (18072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12868.rows), (12534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12869.rows), (13920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12870.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12870.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(10324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12871.rows), (10759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12872.rows), (3894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12873.rows), (8707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12874.rows), (9701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12875.rows), (9929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12876.rows), (9939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12877.rows), (3002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12878.rows), (4129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12879.rows), (4421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12880.rows), (8781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12881.rows), (8793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12882.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12882.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(18101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12883.rows), (4912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12884.rows), (4999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12885.rows), (5114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12886.rows), (5133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12887.rows), (5442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12888.rows), (5452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12889.rows), (5512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12890.rows), (5584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12891.rows), (5791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12892.rows), (5874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12893.rows), (5972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12894.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12894.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(7120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12895.rows), (7268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12896.rows), (7486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12897.rows), (7703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12898.rows), (8133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12899.rows), (8136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12900.rows), (8157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12901.rows), (12932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12902.rows), (16698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12903.rows), (4401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12904.rows), (16595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12905.rows), (4805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12906.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12906.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(4994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12907.rows), (5675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12908.rows), (5713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12909.rows), (5847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12910.rows), (7070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12911.rows), (7128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12912.rows), (7285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12913.rows), (7407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12914.rows), (7652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12915.rows), (7685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12916.rows), (7694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12917.rows), (7729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12918.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12918.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(7835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12919.rows), (8118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12920.rows), (8139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12921.rows), (8177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12922.rows), (8182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12923.rows), (12365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12924.rows), (12492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12925.rows), (12493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12926.rows), (12927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12927.rows), (12933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12928.rows), (13061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12929.rows), (13570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12930.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12930.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(17169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12931.rows), (8147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12932.rows), (12372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12933.rows), (12415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12934.rows), (13009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12935.rows), (13010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12936.rows), (13020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12937.rows), (13021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12938.rows), (13063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12939.rows), (4519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12940.rows), (3504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12941.rows), (3487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12942.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12942.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(3934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12943.rows), (4027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12944.rows), (4048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12945.rows), (12637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12946.rows), (3758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12947.rows), (4003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12948.rows), (4297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12949.rows), (4272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12950.rows), (6285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12951.rows), (3452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12952.rows), (3507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12953.rows), (13290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12954.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12954.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(17693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12955.rows), (5886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12956.rows), (11910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12957.rows), (18596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12958.rows), (3528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12959.rows), (3581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12960.rows), (4603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12961.rows), (13846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12962.rows), (7973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12963.rows), (7986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12964.rows), (10280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12965.rows), (10288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12966.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12966.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(10306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12967.rows), (10310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12968.rows), (10322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12969.rows), (10325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12970.rows), (14722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12971.rows), (14725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12972.rows), (14796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12973.rows), (14799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12974.rows), (14852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12975.rows), (14855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12976.rows), (15888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12977.rows), (15891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12978.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12978.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(10365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12979.rows), (10386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12980.rows), (10403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12981.rows), (10448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12982.rows), (10462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12983.rows), (10469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12984.rows), (4776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12985.rows), (13507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12986.rows), (3655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12987.rows), (9403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12988.rows), (9419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12989.rows), (9428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12990.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12990.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(2807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12991.rows), (2822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12992.rows), (2850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12993.rows), (3882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12994.rows), (8343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12995.rows), (8401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12996.rows), (8403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12997.rows), (13446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12998.rows), (10018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12999.rows), (10643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13000.rows), (10645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13001.rows), (10909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13002.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13002.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(11060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13003.rows), (11187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13004.rows), (11223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13005.rows), (11431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13006.rows), (13219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13007.rows), (13288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13008.rows), (13427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13009.rows), (13460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13010.rows), (15948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13011.rows), (17294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13012.rows), (17311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13013.rows), (9984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13014.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13014.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(10032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13015.rows), (13293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13016.rows), (13308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13017.rows), (17263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13018.rows), (2590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13019.rows), (2643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13020.rows), (2666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13021.rows), (2742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13022.rows), (2750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13023.rows), (2842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13024.rows), (2846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13025.rows), (2911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13026.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13026.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(3842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13027.rows), (10436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13028.rows), (11220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13029.rows), (11336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13030.rows), (11372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13031.rows), (11419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13032.rows), (13438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13033.rows), (17258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13034.rows), (13432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13035.rows), (13521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13036.rows), (17328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13037.rows), (4734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13038.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13038.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(5183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13039.rows), (5414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13040.rows), (5568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13041.rows), (5571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13042.rows), (5703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13043.rows), (5775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13044.rows), (5890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13045.rows), (7060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13046.rows), (7172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13047.rows), (7214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13048.rows), (7249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13049.rows), (7254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13050.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13050.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(7331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13051.rows), (7374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13052.rows), (7466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13053.rows), (7527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13054.rows), (7975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13055.rows), (9808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13056.rows), (10432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13057.rows), (10616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13058.rows), (10625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13059.rows), (10757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13060.rows), (10803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13061.rows), (11099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13062.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13062.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(11113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13063.rows), (11266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13064.rows), (11280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13065.rows), (11496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13066.rows), (11629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13067.rows), (11677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13068.rows), (13187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13069.rows), (13387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13070.rows), (13785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13071.rows), (13843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13072.rows), (17281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13073.rows), (17309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13074.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13074.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(17369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13075.rows), (17388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13076.rows), (3379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13077.rows), (8452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13078.rows), (10630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13079.rows), (10709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13080.rows), (15670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13081.rows), (17396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13082.rows), (17418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13083.rows), (17451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13084.rows), (17821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13085.rows), (17824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13086.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13086.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(6092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13087.rows), (6503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13088.rows), (6525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13089.rows), (6546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13090.rows), (6559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13091.rows), (6680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13092.rows), (7380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13093.rows), (7612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13094.rows), (7672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13095.rows), (7693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13096.rows), (7767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13097.rows), (7781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13098.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13098.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(7923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13099.rows), (7963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13100.rows), (11154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13101.rows), (11309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13102.rows), (11442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13103.rows), (11714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13104.rows), (11915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13105.rows), (12029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13106.rows), (12454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13107.rows), (12516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13108.rows), (12525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13109.rows), (12546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13110.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13110.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(12578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13111.rows), (12580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13112.rows), (12898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13113.rows), (12900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13114.rows), (13033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13115.rows), (13586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13116.rows), (13788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13117.rows), (13928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13118.rows), (14013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13119.rows), (14018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13120.rows), (17386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13121.rows), (17400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13122.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13122.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(17842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13123.rows), (17843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13124.rows), (6448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13125.rows), (6469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13126.rows), (6914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13127.rows), (7618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13128.rows), (11939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13129.rows), (11944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13130.rows), (11946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13131.rows), (12253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13132.rows), (12255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13133.rows), (12332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13134.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13134.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(12392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13135.rows), (12433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13136.rows), (12452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13137.rows), (12622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13138.rows), (12629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13139.rows), (13933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13140.rows), (13975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13141.rows), (7031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13142.rows), (10710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13143.rows), (10811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13144.rows), (10812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13145.rows), (11186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13146.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13146.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(11433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13147.rows), (15981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13148.rows), (5742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13149.rows), (12850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13150.rows), (15993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13151.rows), (10597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13152.rows), (16106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13153.rows), (6470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13154.rows), (11145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13155.rows), (11196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13156.rows), (11306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13157.rows), (11351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13158.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13158.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(10824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13159.rows), (3354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13160.rows), (16745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13161.rows), (11194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13162.rows), (11350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13163.rows), (17205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13164.rows), (17186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13165.rows), (17349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13166.rows), (11942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13167.rows), (7349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13168.rows), (18007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13169.rows), (11924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13170.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13170.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(11926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13171.rows), (17447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13172.rows), (7421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13173.rows), (7496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13174.rows), (7497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13175.rows), (7539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13176.rows), (7721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13177.rows), (7981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13178.rows), (7983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13179.rows), (7691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13180.rows), (16107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13181.rows), (16156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13182.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13182.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(16159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13183.rows), (18088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13184.rows), (17251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13185.rows), (7713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13186.rows), (10646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13187.rows), (18092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13188.rows), (7727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13189.rows), (7994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13190.rows), (17449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13191.rows), (7995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13192.rows), (13965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13193.rows), (2639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13194.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13194.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(17933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13195.rows), (17943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13196.rows), (7149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13197.rows), (17958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13198.rows), (17441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13199.rows), (6520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13200.rows), (11877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13201.rows), (14111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13202.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13202.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover12691To13203

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
