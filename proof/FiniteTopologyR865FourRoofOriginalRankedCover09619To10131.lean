module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09619To09631
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09631To09643
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09643To09655
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09655To09667
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09667To09679
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09679To09691
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09691To09703
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09703To09715
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09715To09727
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09727To09739
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09739To09751
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09751To09763
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09763To09775
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09775To09787
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09787To09799
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09799To09811
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09811To09823
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09823To09835
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09835To09847
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09847To09859
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09859To09871
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09871To09883
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09883To09895
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09895To09907
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09907To09919
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09919To09931
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09931To09943
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09943To09955
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09955To09967
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09967To09979
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09979To09991
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09991To10003
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10003To10015
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10015To10027
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10027To10039
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10039To10051
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10051To10063
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10063To10075
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10075To10087
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10087To10099
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10099To10111
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10111To10123
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10123To10131

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover09619To10131

namespace Group000

def models : List (Nat × Rows) := [(16919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09619.rows), (16977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09620.rows), (18373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09621.rows), (18778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09622.rows), (703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09623.rows), (1344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09624.rows), (12541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09625.rows), (1687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09626.rows), (1690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09627.rows), (5661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09628.rows), (5858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09629.rows), (5965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09630.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09630.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(5974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09631.rows), (11422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09632.rows), (13489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09633.rows), (5304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09634.rows), (5311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09635.rows), (5381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09636.rows), (5513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09637.rows), (5526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09638.rows), (5670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09639.rows), (5743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09640.rows), (5845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09641.rows), (6054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09642.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09642.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(11450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09643.rows), (5350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09644.rows), (2217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09645.rows), (6279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09646.rows), (6314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09647.rows), (18968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09648.rows), (652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09649.rows), (716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09650.rows), (268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09651.rows), (342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09652.rows), (352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09653.rows), (424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09654.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09654.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09655.rows), (1423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09656.rows), (3517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09657.rows), (3631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09658.rows), (3914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09659.rows), (2101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09660.rows), (2242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09661.rows), (2307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09662.rows), (2308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09663.rows), (2310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09664.rows), (2314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09665.rows), (2350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09666.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09666.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(2360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09667.rows), (2364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09668.rows), (344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09669.rows), (372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09670.rows), (1086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09671.rows), (1155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09672.rows), (1419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09673.rows), (3505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09674.rows), (4186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09675.rows), (4411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09676.rows), (4450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09677.rows), (2065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09678.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09678.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(2104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09679.rows), (2137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09680.rows), (2149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09681.rows), (2247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09682.rows), (2334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09683.rows), (11659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09684.rows), (11697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09685.rows), (11778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09686.rows), (11781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09687.rows), (11801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09688.rows), (492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09689.rows), (1366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09690.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09690.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(2463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09691.rows), (3272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09692.rows), (3731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09693.rows), (4131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09694.rows), (4202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09695.rows), (4406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09696.rows), (4426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09697.rows), (4436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09698.rows), (1302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09699.rows), (4789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09700.rows), (4905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09701.rows), (4988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09702.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09702.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(5012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09703.rows), (5015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09704.rows), (5016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09705.rows), (5120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09706.rows), (5195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09707.rows), (5197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09708.rows), (5201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09709.rows), (5205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09710.rows), (5209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09711.rows), (5211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09712.rows), (5224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09713.rows), (5231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09714.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09714.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(5449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09715.rows), (5793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09716.rows), (5811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09717.rows), (5900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09718.rows), (5918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09719.rows), (5929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09720.rows), (5941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09721.rows), (11667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09722.rows), (11687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09723.rows), (11729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09724.rows), (11760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09725.rows), (11793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09726.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09726.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(11832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09727.rows), (2780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09728.rows), (2913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09729.rows), (4182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09730.rows), (2547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09731.rows), (5067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09732.rows), (5070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09733.rows), (5262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09734.rows), (5326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09735.rows), (5365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09736.rows), (5604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09737.rows), (5619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09738.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09738.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(5725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09739.rows), (7802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09740.rows), (7999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09741.rows), (8002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09742.rows), (11579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09743.rows), (11721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09744.rows), (11747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09745.rows), (11934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09746.rows), (17443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09747.rows), (2681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09748.rows), (7689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09749.rows), (7990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09750.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09750.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(1704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09751.rows), (8753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09752.rows), (8750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09753.rows), (13037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09754.rows), (13001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09755.rows), (1042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09756.rows), (1284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09757.rows), (720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09758.rows), (1262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09759.rows), (1265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09760.rows), (1668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09761.rows), (1409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09762.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09762.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(1722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09763.rows), (223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09764.rows), (3730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09765.rows), (2128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09766.rows), (96, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09767.rows), (98, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09768.rows), (1980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09769.rows), (2012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09770.rows), (11787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09771.rows), (2888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09772.rows), (2937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09773.rows), (3816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09774.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09774.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(4024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09775.rows), (4041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09776.rows), (4043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09777.rows), (6165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09778.rows), (6293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09779.rows), (4812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09780.rows), (11843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09781.rows), (1796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09782.rows), (11841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09783.rows), (11844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09784.rows), (11849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09785.rows), (5756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09786.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09786.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(17453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09787.rows), (10049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09788.rows), (10058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09789.rows), (10063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09790.rows), (16440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09791.rows), (16478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09792.rows), (16714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09793.rows), (16968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09794.rows), (16970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09795.rows), (16972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09796.rows), (16996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09797.rows), (17072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09798.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09798.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(17121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09799.rows), (17123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09800.rows), (17124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09801.rows), (18810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09802.rows), (661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09803.rows), (704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09804.rows), (707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09805.rows), (778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09806.rows), (315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09807.rows), (530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09808.rows), (565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09809.rows), (960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09810.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09810.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(1316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09811.rows), (1321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09812.rows), (1487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09813.rows), (1532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09814.rows), (1606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09815.rows), (157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09816.rows), (1652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09817.rows), (10030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09818.rows), (11448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09819.rows), (253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09820.rows), (2072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09821.rows), (3196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09822.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09822.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(7645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09823.rows), (1582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09824.rows), (6023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09825.rows), (6077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09826.rows), (17132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09827.rows), (17062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09828.rows), (17729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09829.rows), (18896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09830.rows), (18970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09831.rows), (2325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09832.rows), (2335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09833.rows), (3921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09834.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09834.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(3329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09835.rows), (5145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09836.rows), (5463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09837.rows), (2111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09838.rows), (7826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09839.rows), (7949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09840.rows), (6012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09841.rows), (6069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09842.rows), (7941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09843.rows), (3906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09844.rows), (2048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09845.rows), (2244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09846.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09846.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(3192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09847.rows), (3317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09848.rows), (3922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09849.rows), (4445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09850.rows), (2168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09851.rows), (2466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09852.rows), (3167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09853.rows), (5267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09854.rows), (11754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09855.rows), (708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09856.rows), (730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09857.rows), (571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09858.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09858.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09859.rows), (807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09860.rows), (1300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09861.rows), (1352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09862.rows), (5574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09863.rows), (5896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09864.rows), (7235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09865.rows), (7237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09866.rows), (7320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09867.rows), (7386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09868.rows), (7457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09869.rows), (7459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09870.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09870.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(5708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09871.rows), (5777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09872.rows), (7624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09873.rows), (7651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09874.rows), (7655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09875.rows), (7788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09876.rows), (7790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09877.rows), (7808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09878.rows), (7812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09879.rows), (7939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09880.rows), (7943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09881.rows), (1161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09882.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09882.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(4454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09883.rows), (234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09884.rows), (793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09885.rows), (1219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09886.rows), (1699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09887.rows), (1707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09888.rows), (1720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09889.rows), (15182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09890.rows), (15190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09891.rows), (15533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09892.rows), (16008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09893.rows), (16429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09894.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09894.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(18886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09895.rows), (561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09896.rows), (672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09897.rows), (680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09898.rows), (733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09899.rows), (845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09900.rows), (1082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09901.rows), (316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09902.rows), (458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09903.rows), (467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09904.rows), (574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09905.rows), (663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09906.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09906.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09907.rows), (875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09908.rows), (994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09909.rows), (1362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09910.rows), (564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09911.rows), (11695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09912.rows), (11783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09913.rows), (11798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09914.rows), (4739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09915.rows), (5465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09916.rows), (5873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09917.rows), (6006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09918.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09918.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(6071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09919.rows), (3524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09920.rows), (2180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09921.rows), (2195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09922.rows), (2223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09923.rows), (2226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09924.rows), (2857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09925.rows), (2238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09926.rows), (2443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09927.rows), (2832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09928.rows), (2854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09929.rows), (4729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09930.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09930.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(5147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09931.rows), (5330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09932.rows), (5971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09933.rows), (5988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09934.rows), (7444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09935.rows), (7455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09936.rows), (2398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09937.rows), (10776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09938.rows), (10783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09939.rows), (10788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09940.rows), (5523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09941.rows), (5813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09942.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09942.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(6031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09943.rows), (6051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09944.rows), (6063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09945.rows), (7775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09946.rows), (7786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09947.rows), (7936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09948.rows), (18773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09949.rows), (2073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09950.rows), (2083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09951.rows), (2124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09952.rows), (2183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09953.rows), (2200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09954.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09954.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(2291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09955.rows), (2315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09956.rows), (392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09957.rows), (2902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09958.rows), (2931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09959.rows), (6289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09960.rows), (2457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09961.rows), (2737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09962.rows), (4287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09963.rows), (17903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09964.rows), (485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09965.rows), (4661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09966.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09966.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(4668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09967.rows), (4774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09968.rows), (5229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09969.rows), (7376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09970.rows), (7439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09971.rows), (11681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09972.rows), (4651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09973.rows), (5418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09974.rows), (5766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09975.rows), (7924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09976.rows), (7824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09977.rows), (799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09978.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09978.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09979.rows), (797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09980.rows), (2074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09981.rows), (242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09982.rows), (2005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09983.rows), (2305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09984.rows), (2327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09985.rows), (40, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09986.rows), (94, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09987.rows), (119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09988.rows), (6229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09989.rows), (6292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09990.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09990.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(2250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09991.rows), (2282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09992.rows), (2298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09993.rows), (2348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09994.rows), (6253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09995.rows), (6280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09996.rows), (2468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09997.rows), (3970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09998.rows), (375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09999.rows), (4731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10000.rows), (4743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10001.rows), (4793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10002.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10002.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(4816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10003.rows), (4819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10004.rows), (5219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10005.rows), (5275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10006.rows), (7061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10007.rows), (7195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10008.rows), (7431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10009.rows), (11634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10010.rows), (11680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10011.rows), (17825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10012.rows), (5135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10013.rows), (5276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10014.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10014.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(6479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10015.rows), (6795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10016.rows), (6953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10017.rows), (7519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10018.rows), (7596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10019.rows), (7614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10020.rows), (11717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10021.rows), (12169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10022.rows), (12485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10023.rows), (12566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10024.rows), (12573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10025.rows), (12575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10026.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10026.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(12953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10027.rows), (7921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10028.rows), (12042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10029.rows), (742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10030.rows), (921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10031.rows), (1048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10032.rows), (1147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10033.rows), (419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10034.rows), (940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10035.rows), (1046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10036.rows), (1479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10037.rows), (472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10038.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10038.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(1412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10039.rows), (4417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10040.rows), (954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10041.rows), (11804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10042.rows), (4523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10043.rows), (5598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10044.rows), (5625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10045.rows), (5982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10046.rows), (11767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10047.rows), (5474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10048.rows), (5678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10049.rows), (5863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10050.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10050.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(11848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10051.rows), (5750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10052.rows), (6059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10053.rows), (11846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10054.rows), (1214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10055.rows), (1037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10056.rows), (1143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10057.rows), (1119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10058.rows), (1133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10059.rows), (1317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10060.rows), (1359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10061.rows), (1432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10062.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10062.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(1577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10063.rows), (5954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10064.rows), (5370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10065.rows), (6045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10066.rows), (18973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10067.rows), (15484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10068.rows), (16438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10069.rows), (16460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10070.rows), (16905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10071.rows), (350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10072.rows), (454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10073.rows), (5978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10074.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10074.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(4972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10075.rows), (5367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10076.rows), (7084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10077.rows), (11751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10078.rows), (17855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10079.rows), (7058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10080.rows), (12411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10081.rows), (7577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10082.rows), (12250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10083.rows), (12414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10084.rows), (12615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10085.rows), (4858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10086.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10086.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(15161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10087.rows), (6579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10088.rows), (6533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10089.rows), (255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10090.rows), (378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10091.rows), (5951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10092.rows), (16871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10093.rows), (2092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10094.rows), (2095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10095.rows), (224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10096.rows), (227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10097.rows), (2932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10098.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10098.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(2343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10099.rows), (7304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10100.rows), (4400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10101.rows), (1308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10102.rows), (12524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10103.rows), (12561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10104.rows), (12591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10105.rows), (12596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10106.rows), (12598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10107.rows), (12633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10108.rows), (12635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10109.rows), (1573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10110.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10110.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10111.rows), (829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10112.rows), (872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10113.rows), (898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10114.rows), (178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10115.rows), (603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10116.rows), (803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10117.rows), (899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10118.rows), (955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10119.rows), (973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10120.rows), (3511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10121.rows), (3685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10122.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10122.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(3706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10123.rows), (2106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10124.rows), (2175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10125.rows), (2326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10126.rows), (2340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10127.rows), (2353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10128.rows), (2370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10129.rows), (21, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10130.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10130.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover09619To10131

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
