module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17611To17623
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17623To17635
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17635To17647
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17647To17659
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17659To17671
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17671To17683
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17683To17695
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17695To17707
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17707To17719
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17719To17731
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17731To17743
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17743To17755
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17755To17758

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover17611To17758

namespace Group000

def models : List (Nat × Rows) := [(13421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17611.rows), (13448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17612.rows), (18847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17613.rows), (9723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17614.rows), (15741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17615.rows), (16048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17616.rows), (16118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17617.rows), (15056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17618.rows), (15747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17619.rows), (16232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17620.rows), (16747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17621.rows), (17518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17622.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17622.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(17527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17623.rows), (16878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17624.rows), (16563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17625.rows), (14824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17626.rows), (13126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17627.rows), (16562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17628.rows), (15834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17629.rows), (18390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17630.rows), (18404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17631.rows), (18673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17632.rows), (8858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17633.rows), (15880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17634.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17634.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(18413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17635.rows), (16182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17636.rows), (14407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17637.rows), (16843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17638.rows), (16828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17639.rows), (18523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17640.rows), (15683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17641.rows), (16352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17642.rows), (16382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17643.rows), (14873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17644.rows), (15703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17645.rows), (17766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17646.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17646.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(15020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17647.rows), (8869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17648.rows), (15556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17649.rows), (18150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17650.rows), (16163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17651.rows), (16931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17652.rows), (16952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17653.rows), (18151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17654.rows), (18629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17655.rows), (15197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17656.rows), (18779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17657.rows), (16250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17658.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17658.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(18378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17659.rows), (15469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17660.rows), (16167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17661.rows), (17576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17662.rows), (18743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17663.rows), (15344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17664.rows), (8109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17665.rows), (15685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17666.rows), (16014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17667.rows), (15297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17668.rows), (18801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17669.rows), (18805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17670.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17670.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(16788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17671.rows), (17727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17672.rows), (18491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17673.rows), (13100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17674.rows), (18288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17675.rows), (17616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17676.rows), (18532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17677.rows), (18305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17678.rows), (16533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17679.rows), (18405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17680.rows), (17544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17681.rows), (14078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17682.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17682.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(13086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17683.rows), (15688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17684.rows), (18804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17685.rows), (15578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17686.rows), (16754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17687.rows), (15194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17688.rows), (15226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17689.rows), (15282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17690.rows), (18875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17691.rows), (15261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17692.rows), (15267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17693.rows), (15254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17694.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17694.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(15271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17695.rows), (10080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17696.rows), (10259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17697.rows), (10315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17698.rows), (16487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17699.rows), (17715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17700.rows), (16706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17701.rows), (16748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17702.rows), (16772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17703.rows), (15325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17704.rows), (15381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17705.rows), (15549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17706.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17706.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(18324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17707.rows), (15266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17708.rows), (17464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17709.rows), (16982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17710.rows), (17079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17711.rows), (17344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17712.rows), (18375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17713.rows), (18379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17714.rows), (16150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17715.rows), (18768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17716.rows), (15109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17717.rows), (10096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17718.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17718.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(10099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17719.rows), (13142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17720.rows), (9031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17721.rows), (9240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17722.rows), (18371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17723.rows), (15559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17724.rows), (17603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17725.rows), (17613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17726.rows), (18440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17727.rows), (16050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17728.rows), (16076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17729.rows), (14644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17730.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17730.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(17790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17731.rows), (14487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17732.rows), (18364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17733.rows), (15572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17734.rows), (17484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17735.rows), (14600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17736.rows), (16737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17737.rows), (17795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17738.rows), (15823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17739.rows), (17096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17740.rows), (15590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17741.rows), (10191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17742.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17742.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(16732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17743.rows), (16694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17744.rows), (10860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17745.rows), (10173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17746.rows), (10182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17747.rows), (16206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17748.rows), (18840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17749.rows), (18714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17750.rows), (18697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17751.rows), (18731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17752.rows), (10091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17753.rows), (10092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17754.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17754.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(9725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17755.rows), (17114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17756.rows), (10081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17757.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17757.first_cover

end Group012

def models : List (Nat × Rows) := (((Group000.models ++ (Group001.models ++ Group002.models)) ++ (Group003.models ++ (Group004.models ++ Group005.models))) ++ ((Group006.models ++ (Group007.models ++ Group008.models)) ++ ((Group009.models ++ Group010.models) ++ (Group011.models ++ Group012.models))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions (DispositionBank.append Group001.dispositions Group002.dispositions)) (DispositionBank.append Group003.dispositions (DispositionBank.append Group004.dispositions Group005.dispositions))) (DispositionBank.append (DispositionBank.append Group006.dispositions (DispositionBank.append Group007.dispositions Group008.dispositions)) (DispositionBank.append (DispositionBank.append Group009.dispositions Group010.dispositions) (DispositionBank.append Group011.dispositions Group012.dispositions))))

theorem count : models.length = 147 := rfl

#print axioms complete
#print axioms count
end RankedCover17611To17758

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
