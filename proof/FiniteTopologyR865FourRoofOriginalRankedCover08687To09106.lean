module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08687To08699
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08699To08711
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08711To08723
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08723To08735
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08735To08747
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08747To08759
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08759To08771
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08771To08783
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08783To08795
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08795To08807
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08807To08819
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08819To08831
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08831To08843
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08843To08855
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08855To08867
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08867To08879
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08879To08891
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08891To08903
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08903To08915
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08915To08927
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08927To08939
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08939To08951
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08951To08963
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08963To08975
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08975To08987
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08987To08999
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt08999To09011
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09011To09023
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09023To09035
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09035To09047
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09047To09059
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09059To09071
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09071To09083
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09083To09095
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt09095To09106

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover08687To09106

namespace Group000

def models : List (Nat × Rows) := [(15372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08687.rows), (15557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08688.rows), (16001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08689.rows), (16112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08690.rows), (16552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08691.rows), (16553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08692.rows), (7998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08693.rows), (18937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08694.rows), (17772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08695.rows), (18892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08696.rows), (5628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08697.rows), (5731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08698.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08698.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(5827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08699.rows), (5855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08700.rows), (5940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08701.rows), (5944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08702.rows), (5950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08703.rows), (5630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08704.rows), (5667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08705.rows), (726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08706.rows), (760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08707.rows), (916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08708.rows), (917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08709.rows), (929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08710.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08710.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(1066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08711.rows), (1101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08712.rows), (1166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08713.rows), (1167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08714.rows), (1255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08715.rows), (1282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08716.rows), (591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08717.rows), (612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08718.rows), (647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08719.rows), (721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08720.rows), (771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08721.rows), (856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08722.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08722.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08723.rows), (911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08724.rows), (947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08725.rows), (974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08726.rows), (1012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08727.rows), (1067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08728.rows), (1093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08729.rows), (1099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08730.rows), (1140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08731.rows), (1164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08732.rows), (1190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08733.rows), (1217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08734.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08734.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(1232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08735.rows), (1272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08736.rows), (1287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08737.rows), (1381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08738.rows), (1465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08739.rows), (1497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08740.rows), (1518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08741.rows), (1658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08742.rows), (455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08743.rows), (1357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08744.rows), (1504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08745.rows), (1530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08746.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08746.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(1552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08747.rows), (1654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08748.rows), (1013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08749.rows), (1107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08750.rows), (170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08751.rows), (476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08752.rows), (1244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08753.rows), (1298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08754.rows), (1586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08755.rows), (1709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08756.rows), (508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08757.rows), (1288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08758.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08758.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(1297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08759.rows), (7719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08760.rows), (7886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08761.rows), (11541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08762.rows), (11543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08763.rows), (11702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08764.rows), (16731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08765.rows), (18925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08766.rows), (4823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08767.rows), (4824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08768.rows), (7901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08769.rows), (7992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08770.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08770.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(18458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08771.rows), (18935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08772.rows), (8832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08773.rows), (8833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08774.rows), (8834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08775.rows), (8846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08776.rows), (8847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08777.rows), (8852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08778.rows), (8855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08779.rows), (8863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08780.rows), (8871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08781.rows), (8872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08782.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08782.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(8873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08783.rows), (8881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08784.rows), (8882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08785.rows), (8896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08786.rows), (8920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08787.rows), (8925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08788.rows), (8958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08789.rows), (8959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08790.rows), (9009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08791.rows), (9010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08792.rows), (9011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08793.rows), (10070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08794.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08794.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(10203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08795.rows), (10208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08796.rows), (10213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08797.rows), (10257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08798.rows), (13098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08799.rows), (13529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08800.rows), (13543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08801.rows), (14082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08802.rows), (14505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08803.rows), (14544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08804.rows), (14566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08805.rows), (14627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08806.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08806.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(14653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08807.rows), (14654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08808.rows), (14764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08809.rows), (14822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08810.rows), (15122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08811.rows), (15358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08812.rows), (15383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08813.rows), (15399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08814.rows), (15587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08815.rows), (15996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08816.rows), (16109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08817.rows), (16127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08818.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08818.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(16279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08819.rows), (16288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08820.rows), (16297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08821.rows), (16312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08822.rows), (16545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08823.rows), (16626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08824.rows), (16636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08825.rows), (16637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08826.rows), (16656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08827.rows), (16825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08828.rows), (16827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08829.rows), (17151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08830.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08830.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(18249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08831.rows), (18329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08832.rows), (18339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08833.rows), (18568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08834.rows), (18949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08835.rows), (18951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08836.rows), (18954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08837.rows), (18957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08838.rows), (18958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08839.rows), (4456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08840.rows), (881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08841.rows), (629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08842.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08842.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(3899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08843.rows), (121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08844.rows), (407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08845.rows), (1123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08846.rows), (1124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08847.rows), (1150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08848.rows), (3323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08849.rows), (3908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08850.rows), (2212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08851.rows), (41, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08852.rows), (3404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08853.rows), (3453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08854.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08854.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(4997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08855.rows), (5138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08856.rows), (488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08857.rows), (5122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08858.rows), (6019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08859.rows), (1283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08860.rows), (1227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08861.rows), (1281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08862.rows), (1225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08863.rows), (4607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08864.rows), (17087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08865.rows), (8874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08866.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08866.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(10193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08867.rows), (10197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08868.rows), (14675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08869.rows), (15405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08870.rows), (16620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08871.rows), (16858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08872.rows), (18345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08873.rows), (18747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08874.rows), (4606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08875.rows), (7895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08876.rows), (18966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08877.rows), (7997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08878.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08878.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(10069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08879.rows), (15487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08880.rows), (18902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08881.rows), (5997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08882.rows), (6011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08883.rows), (5879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08884.rows), (6068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08885.rows), (886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08886.rows), (1185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08887.rows), (1630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08888.rows), (1679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08889.rows), (1706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08890.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08890.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08891.rows), (1656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08892.rows), (608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08893.rows), (1628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08894.rows), (1017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08895.rows), (8104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08896.rows), (8119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08897.rows), (10189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08898.rows), (13069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08899.rows), (14114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08900.rows), (14177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08901.rows), (14209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08902.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08902.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(14277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08903.rows), (14472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08904.rows), (14479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08905.rows), (14489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08906.rows), (14619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08907.rows), (14624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08908.rows), (14937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08909.rows), (14985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08910.rows), (15039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08911.rows), (15374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08912.rows), (15681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08913.rows), (15686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08914.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08914.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(15687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08915.rows), (15829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08916.rows), (15995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08917.rows), (16020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08918.rows), (16035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08919.rows), (16070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08920.rows), (16089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08921.rows), (16137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08922.rows), (16212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08923.rows), (16214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08924.rows), (16218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08925.rows), (16458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08926.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08926.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(16605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08927.rows), (16609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08928.rows), (16615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08929.rows), (16618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08930.rows), (16806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08931.rows), (16808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08932.rows), (16815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08933.rows), (16841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08934.rows), (17650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08935.rows), (18581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08936.rows), (11827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08937.rows), (850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08938.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08938.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(1229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08939.rows), (1456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08940.rows), (1510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08941.rows), (1669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08942.rows), (1700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08943.rows), (1034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08944.rows), (393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08945.rows), (17088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08946.rows), (18933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08947.rows), (18934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08948.rows), (15604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08949.rows), (18936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08950.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08950.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(18965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08951.rows), (10195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08952.rows), (14527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08953.rows), (15491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08954.rows), (15594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08955.rows), (15697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08956.rows), (16036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08957.rows), (16110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08958.rows), (16874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08959.rows), (17016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08960.rows), (18891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08961.rows), (673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08962.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08962.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08963.rows), (827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08964.rows), (650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08965.rows), (670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08966.rows), (781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08967.rows), (855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08968.rows), (1138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08969.rows), (1474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08970.rows), (1596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08971.rows), (2155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08972.rows), (261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08973.rows), (843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08974.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08974.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(1299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08975.rows), (1326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08976.rows), (1367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08977.rows), (1931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08978.rows), (2154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08979.rows), (484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08980.rows), (5622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08981.rows), (5626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08982.rows), (5674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08983.rows), (7301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08984.rows), (1670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08985.rows), (566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08986.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08986.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08987.rows), (667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08988.rows), (831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08989.rows), (931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08990.rows), (1171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08991.rows), (108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08992.rows), (588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08993.rows), (604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08994.rows), (648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08995.rows), (735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08996.rows), (946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08997.rows), (1075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08998.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08998.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(1120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08999.rows), (1363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09000.rows), (1475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09001.rows), (1501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09002.rows), (1533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09003.rows), (3722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09004.rows), (3726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09005.rows), (2290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09006.rows), (158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09007.rows), (177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09008.rows), (254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09009.rows), (322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09010.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart08999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09010.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09011.rows), (568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09012.rows), (1588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09013.rows), (1684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09014.rows), (2363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09015.rows), (2379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09016.rows), (11814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09017.rows), (18917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09018.rows), (2473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09019.rows), (5148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09020.rows), (5611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09021.rows), (5613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09022.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09022.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(5995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09023.rows), (18511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09024.rows), (17012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09025.rows), (882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09026.rows), (915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09027.rows), (1098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09028.rows), (1264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09029.rows), (1285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09030.rows), (1451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09031.rows), (1403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09032.rows), (1525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09033.rows), (5659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09034.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09034.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(5854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09035.rows), (5963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09036.rows), (5970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09037.rows), (14452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09038.rows), (5302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09039.rows), (5309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09040.rows), (5379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09041.rows), (5511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09042.rows), (5522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09043.rows), (5666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09044.rows), (5741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09045.rows), (5843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09046.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09046.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(6050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09047.rows), (5348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09048.rows), (14455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09049.rows), (8823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09050.rows), (8824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09051.rows), (8826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09052.rows), (8838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09053.rows), (8839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09054.rows), (8859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09055.rows), (10104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09056.rows), (10139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09057.rows), (14502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09058.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09058.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(14542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09059.rows), (14563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09060.rows), (15220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09061.rows), (15355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09062.rows), (15369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09063.rows), (15389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09064.rows), (15392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09065.rows), (16720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09066.rows), (16801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09067.rows), (16803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09068.rows), (16821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09069.rows), (16823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09070.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09070.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(16838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09071.rows), (18421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09072.rows), (18746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09073.rows), (18759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09074.rows), (18813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09075.rows), (18816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09076.rows), (1180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09077.rows), (772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09078.rows), (1128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09079.rows), (1492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09080.rows), (558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09081.rows), (1115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09082.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09082.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09083.rows), (2035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09084.rows), (2034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09085.rows), (2053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09086.rows), (2077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09087.rows), (2109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09088.rows), (2339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09089.rows), (2464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09090.rows), (2481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09091.rows), (11149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09092.rows), (11201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09093.rows), (11234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09094.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09094.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(11312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09095.rows), (11382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09096.rows), (11355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09097.rows), (1593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09098.rows), (3911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09099.rows), (13075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09100.rows), (14581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09101.rows), (15370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09102.rows), (15551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09103.rows), (16231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09104.rows), (16455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09105.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart09105.first_cover

end Group034

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ Group003.models)) ++ ((Group004.models ++ Group005.models) ++ (Group006.models ++ Group007.models))) ++ (((Group008.models ++ Group009.models) ++ (Group010.models ++ Group011.models)) ++ ((Group012.models ++ Group013.models) ++ (Group014.models ++ (Group015.models ++ Group016.models))))) ++ ((((Group017.models ++ Group018.models) ++ (Group019.models ++ Group020.models)) ++ ((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models)))) ++ (((Group026.models ++ Group027.models) ++ (Group028.models ++ Group029.models)) ++ ((Group030.models ++ Group031.models) ++ (Group032.models ++ (Group033.models ++ Group034.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions Group003.dispositions)) (DispositionBank.append (DispositionBank.append Group004.dispositions Group005.dispositions) (DispositionBank.append Group006.dispositions Group007.dispositions))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group008.dispositions Group009.dispositions) (DispositionBank.append Group010.dispositions Group011.dispositions)) (DispositionBank.append (DispositionBank.append Group012.dispositions Group013.dispositions) (DispositionBank.append Group014.dispositions (DispositionBank.append Group015.dispositions Group016.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group017.dispositions Group018.dispositions) (DispositionBank.append Group019.dispositions Group020.dispositions)) (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group026.dispositions Group027.dispositions) (DispositionBank.append Group028.dispositions Group029.dispositions)) (DispositionBank.append (DispositionBank.append Group030.dispositions Group031.dispositions) (DispositionBank.append Group032.dispositions (DispositionBank.append Group033.dispositions Group034.dispositions))))))

theorem count : models.length = 419 := rfl

#print axioms complete
#print axioms count
end RankedCover08687To09106

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
