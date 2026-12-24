module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10643To10655
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10655To10667
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10667To10679
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10679To10691
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10691To10703
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10703To10715
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10715To10727
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10727To10739
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10739To10751
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10751To10763
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10763To10775
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10775To10787
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10787To10799
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10799To10811
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10811To10823
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10823To10835
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10835To10847
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10847To10859
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10859To10871
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10871To10883
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10883To10895
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10895To10907
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10907To10919
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10919To10931
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10931To10943
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10943To10955
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10955To10967
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10967To10979
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10979To10991
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10991To11003
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11003To11015
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11015To11027
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11027To11039
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11039To11051
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11051To11063
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11063To11075
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11075To11087
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11087To11099
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11099To11111
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11111To11123
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11123To11135
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11135To11147
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt11147To11155

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover10643To11155

namespace Group000

def models : List (Nat × Rows) := [(17872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10643.rows), (6255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10644.rows), (2768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10645.rows), (17827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10646.rows), (17873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10647.rows), (17896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10648.rows), (4791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10649.rows), (5014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10650.rows), (5144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10651.rows), (5236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10652.rows), (5277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10653.rows), (5627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10654.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10654.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(5945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10655.rows), (7050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10656.rows), (7073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10657.rows), (7088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10658.rows), (7092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10659.rows), (7209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10660.rows), (7216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10661.rows), (11471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10662.rows), (11699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10663.rows), (11700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10664.rows), (4790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10665.rows), (5629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10666.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10666.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(7611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10667.rows), (7615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10668.rows), (7745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10669.rows), (7766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10670.rows), (7770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10671.rows), (11476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10672.rows), (11502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10673.rows), (11929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10674.rows), (12171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10675.rows), (12172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10676.rows), (12363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10677.rows), (12409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10678.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10678.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(12543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10679.rows), (12568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10680.rows), (12572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10681.rows), (6981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10682.rows), (7633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10683.rows), (12087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10684.rows), (12331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10685.rows), (9001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10686.rows), (2237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10687.rows), (2142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10688.rows), (9991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10689.rows), (822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10690.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10690.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(2233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10691.rows), (2261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10692.rows), (2309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10693.rows), (2345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10694.rows), (2355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10695.rows), (249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10696.rows), (4096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10697.rows), (4576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10698.rows), (2450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10699.rows), (4611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10700.rows), (5938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10701.rows), (4092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10702.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10702.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(17317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10703.rows), (7653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10704.rows), (12599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10705.rows), (12636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10706.rows), (15162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10707.rows), (15486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10708.rows), (16899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10709.rows), (17004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10710.rows), (17018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10711.rows), (17023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10712.rows), (1254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10713.rows), (3016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10714.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10714.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(5430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10715.rows), (5888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10716.rows), (4886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10717.rows), (1079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10718.rows), (1069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10719.rows), (1137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10720.rows), (2460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10721.rows), (2930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10722.rows), (17878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10723.rows), (4785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10724.rows), (7435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10725.rows), (7438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10726.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10726.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(6984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10727.rows), (6986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10728.rows), (11498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10729.rows), (710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10730.rows), (766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10731.rows), (2093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10732.rows), (841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10733.rows), (1172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10734.rows), (2201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10735.rows), (2275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10736.rows), (2311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10737.rows), (382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10738.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10738.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10739.rows), (1117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10740.rows), (1132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10741.rows), (1408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10742.rows), (1434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10743.rows), (3703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10744.rows), (4549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10745.rows), (8592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10746.rows), (2278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10747.rows), (2367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10748.rows), (11583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10749.rows), (11616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10750.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10750.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(11693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10751.rows), (11762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10752.rows), (3035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10753.rows), (4196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10754.rows), (409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10755.rows), (1313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10756.rows), (1401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10757.rows), (5065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10758.rows), (5207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10759.rows), (5230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10760.rows), (5324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10761.rows), (5588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10762.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10762.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(5820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10763.rows), (5907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10764.rows), (5943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10765.rows), (9004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10766.rows), (9369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10767.rows), (11822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10768.rows), (11834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10769.rows), (13145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10770.rows), (13312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10771.rows), (3331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10772.rows), (4818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10773.rows), (5467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10774.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10774.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(6530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10775.rows), (11589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10776.rows), (2886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10777.rows), (5614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10778.rows), (5984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10779.rows), (7091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10780.rows), (7193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10781.rows), (5746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10782.rows), (5751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10783.rows), (6780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10784.rows), (6951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10785.rows), (12068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10786.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10786.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(12248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10787.rows), (12306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10788.rows), (7584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10789.rows), (2358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10790.rows), (8166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10791.rows), (2400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10792.rows), (5425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10793.rows), (7090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10794.rows), (6537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10795.rows), (6583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10796.rows), (6587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10797.rows), (12584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10798.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10798.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(12589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10799.rows), (12336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10800.rows), (12626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10801.rows), (12631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10802.rows), (7462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10803.rows), (7793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10804.rows), (12514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10805.rows), (12555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10806.rows), (12586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10807.rows), (6991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10808.rows), (7948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10809.rows), (12390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10810.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10810.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(12431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10811.rows), (12458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10812.rows), (12628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10813.rows), (5762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10814.rows), (15154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10815.rows), (106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10816.rows), (238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10817.rows), (3863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10818.rows), (3898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10819.rows), (3928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10820.rows), (6214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10821.rows), (6220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10822.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10822.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(6222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10823.rows), (6225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10824.rows), (6227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10825.rows), (1918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10826.rows), (1946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10827.rows), (1954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10828.rows), (1967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10829.rows), (1977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10830.rows), (2159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10831.rows), (118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10832.rows), (367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10833.rows), (373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10834.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10834.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10835.rows), (2821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10836.rows), (3561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10837.rows), (3781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10838.rows), (3897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10839.rows), (3936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10840.rows), (3945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10841.rows), (3966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10842.rows), (3988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10843.rows), (3991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10844.rows), (3998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10845.rows), (4032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10846.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10846.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(4049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10847.rows), (4063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10848.rows), (4077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10849.rows), (4087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10850.rows), (4145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10851.rows), (4274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10852.rows), (4438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10853.rows), (4451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10854.rows), (4527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10855.rows), (4536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10856.rows), (4541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10857.rows), (4550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10858.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10858.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(4564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10859.rows), (4565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10860.rows), (4575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10861.rows), (6189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10862.rows), (6287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10863.rows), (17862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10864.rows), (2115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10865.rows), (2157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10866.rows), (2221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10867.rows), (6238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10868.rows), (6261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10869.rows), (6272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10870.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10870.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(6273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10871.rows), (10031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10872.rows), (2430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10873.rows), (2436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10874.rows), (2612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10875.rows), (2642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10876.rows), (2743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10877.rows), (2797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10878.rows), (3571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10879.rows), (3820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10880.rows), (3823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10881.rows), (3825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10882.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10882.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(3829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10883.rows), (3931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10884.rows), (3963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10885.rows), (3984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10886.rows), (3992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10887.rows), (4005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10888.rows), (4006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10889.rows), (4050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10890.rows), (4052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10891.rows), (4068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10892.rows), (4094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10893.rows), (4258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10894.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10894.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(4273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10895.rows), (4286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10896.rows), (4294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10897.rows), (4434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10898.rows), (4485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10899.rows), (4502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10900.rows), (4535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10901.rows), (4571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10902.rows), (4573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10903.rows), (4578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10904.rows), (4588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10905.rows), (4592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10906.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10906.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(4608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10907.rows), (6294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10908.rows), (6297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10909.rows), (6299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10910.rows), (17884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10911.rows), (17902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10912.rows), (16, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10913.rows), (5300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10914.rows), (5780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10915.rows), (5857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10916.rows), (5876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10917.rows), (5955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10918.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10918.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(5958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10919.rows), (5973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10920.rows), (7165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10921.rows), (7365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10922.rows), (1854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10923.rows), (2425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10924.rows), (2435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10925.rows), (3338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10926.rows), (3371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10927.rows), (4054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10928.rows), (4059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10929.rows), (4091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10930.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10930.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(4220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10931.rows), (4237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10932.rows), (4404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10933.rows), (4458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10934.rows), (4475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10935.rows), (4508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10936.rows), (4516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10937.rows), (4518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10938.rows), (4589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10939.rows), (4597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10940.rows), (4599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10941.rows), (4605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10942.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10942.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(6302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10943.rows), (5305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10944.rows), (5374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10945.rows), (5517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10946.rows), (5669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10947.rows), (5687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10948.rows), (6308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10949.rows), (6309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10950.rows), (6536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10951.rows), (6678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10952.rows), (6940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10953.rows), (7055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10954.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10954.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(7299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10955.rows), (7759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10956.rows), (4207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10957.rows), (6009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10958.rows), (13589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10959.rows), (16860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10960.rows), (1467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10961.rows), (1469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10962.rows), (3497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10963.rows), (3500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10964.rows), (3506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10965.rows), (3510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10966.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10966.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(3692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10967.rows), (3861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10968.rows), (3871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10969.rows), (3888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10970.rows), (3891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10971.rows), (3910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10972.rows), (2181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10973.rows), (13520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10974.rows), (9909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10975.rows), (1389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10976.rows), (1436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10977.rows), (3333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10978.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10978.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(3490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10979.rows), (3508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10980.rows), (3856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10981.rows), (3875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10982.rows), (3876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10983.rows), (4156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10984.rows), (4344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10985.rows), (4361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10986.rows), (4377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10987.rows), (4381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10988.rows), (4391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10989.rows), (4416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10990.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10990.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(2153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10991.rows), (11524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10992.rows), (9659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10993.rows), (2890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10994.rows), (3025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10995.rows), (3142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10996.rows), (3187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10997.rows), (3392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10998.rows), (3676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10999.rows), (4158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11000.rows), (4390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11001.rows), (17876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11002.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11002.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(4756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11003.rows), (4865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11004.rows), (5123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11005.rows), (5182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11006.rows), (5248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11007.rows), (5567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11008.rows), (5569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11009.rows), (5591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11010.rows), (5610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11011.rows), (5720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11012.rows), (5773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11013.rows), (5953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11014.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11014.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(5993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11015.rows), (5996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11016.rows), (7493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11017.rows), (7878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11018.rows), (7885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11019.rows), (7892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11020.rows), (7896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11021.rows), (10548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11022.rows), (11428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11023.rows), (11464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11024.rows), (11527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11025.rows), (17438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11026.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11026.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(1772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11027.rows), (3201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11028.rows), (5164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11029.rows), (6686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11030.rows), (7861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11031.rows), (7907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11032.rows), (11140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11033.rows), (11302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11034.rows), (11742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11035.rows), (11914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11036.rows), (12061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11037.rows), (12064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11038.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11038.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(12113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11039.rows), (12162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11040.rows), (12179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11041.rows), (12297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11042.rows), (12360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11043.rows), (12408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11044.rows), (12447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11045.rows), (12469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11046.rows), (12475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11047.rows), (12477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11048.rows), (12528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11049.rows), (12564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11050.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11050.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(12579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11051.rows), (13858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11052.rows), (5480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11053.rows), (11945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11054.rows), (12039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11055.rows), (12066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11056.rows), (12067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11057.rows), (12217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11058.rows), (12246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11059.rows), (12254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11060.rows), (12402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11061.rows), (12404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11062.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11062.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(12441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11063.rows), (12607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11064.rows), (12621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11065.rows), (3927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11066.rows), (2099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11067.rows), (2300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11068.rows), (2351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11069.rows), (3516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11070.rows), (2441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11071.rows), (5232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11072.rows), (5234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11073.rows), (5458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11074.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11074.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(5933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11075.rows), (2475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11076.rows), (5712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11077.rows), (1328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11078.rows), (2108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11079.rows), (2234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11080.rows), (2260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11081.rows), (2354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11082.rows), (2199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11083.rows), (2396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11084.rows), (2452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11085.rows), (5363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11086.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11086.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(5471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11087.rows), (5615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11088.rows), (5822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11089.rows), (11748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11090.rows), (6036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11091.rows), (8741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11092.rows), (5917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11093.rows), (2426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11094.rows), (17987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11095.rows), (18111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11096.rows), (18112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11097.rows), (2116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11098.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11098.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(2117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11099.rows), (2132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11100.rows), (10487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11101.rows), (10491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11102.rows), (15896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11103.rows), (17410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11104.rows), (12565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11105.rows), (5289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11106.rows), (12247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11107.rows), (5400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11108.rows), (4149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11109.rows), (7298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11110.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11110.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(16900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11111.rows), (6191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11112.rows), (3732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11113.rows), (6284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11114.rows), (17840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11115.rows), (4252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11116.rows), (6590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11117.rows), (2139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11118.rows), (2204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11119.rows), (4548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11120.rows), (2401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11121.rows), (3784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11122.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11122.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(4040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11123.rows), (4061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11124.rows), (4083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11125.rows), (4590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11126.rows), (10765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11127.rows), (4236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11128.rows), (9427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11129.rows), (3929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11130.rows), (4557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11131.rows), (2654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11132.rows), (3799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11133.rows), (3975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11134.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11134.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(5985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11135.rows), (6002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11136.rows), (7979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11137.rows), (7987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11138.rows), (5752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11139.rows), (330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11140.rows), (594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11141.rows), (3390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11142.rows), (4587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11143.rows), (3202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11144.rows), (116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11145.rows), (2059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11146.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11146.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11147.rows), (1970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11148.rows), (2408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11149.rows), (2476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11150.rows), (3402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11151.rows), (4002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11152.rows), (4296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11153.rows), (8740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11154.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart11154.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover10643To11155

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
