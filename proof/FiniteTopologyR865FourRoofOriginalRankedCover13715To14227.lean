module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13715To13727
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13727To13739
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13739To13751
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13751To13763
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13763To13775
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13775To13787
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13787To13799
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13799To13811
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13811To13823
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13823To13835
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13835To13847
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13847To13859
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13859To13871
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13871To13883
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13883To13895
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13895To13907
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13907To13919
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13919To13931
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13931To13943
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13943To13955
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13955To13967
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13967To13979
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13979To13991
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13991To14003
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14003To14015
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14015To14027
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14027To14039
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14039To14051
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14051To14063
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14063To14075
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14075To14087
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14087To14099
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14099To14111
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14111To14123
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14123To14135
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14135To14147
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14147To14159
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14159To14171
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14171To14183
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14183To14195
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14195To14207
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14207To14219
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14219To14227

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover13715To14227

namespace Group000

def models : List (Nat × Rows) := [(12612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13715.rows), (14049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13716.rows), (4371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13717.rows), (12594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13718.rows), (9153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13719.rows), (9410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13720.rows), (9319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13721.rows), (9805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13722.rows), (2649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13723.rows), (2650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13724.rows), (2662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13725.rows), (2728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13726.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13726.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(2794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13727.rows), (2819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13728.rows), (2835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13729.rows), (2836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13730.rows), (2841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13731.rows), (3600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13732.rows), (3606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13733.rows), (8595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13734.rows), (8599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13735.rows), (13411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13736.rows), (9286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13737.rows), (13471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13738.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13738.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(13473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13739.rows), (10715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13740.rows), (11345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13741.rows), (11375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13742.rows), (13241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13743.rows), (13386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13744.rows), (13409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13745.rows), (13437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13746.rows), (15965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13747.rows), (13202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13748.rows), (17301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13749.rows), (2594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13750.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13750.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(2610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13751.rows), (2795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13752.rows), (8344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13753.rows), (8346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13754.rows), (8399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13755.rows), (8400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13756.rows), (17229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13757.rows), (18081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13758.rows), (18638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13759.rows), (13234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13760.rows), (7035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13761.rows), (7071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13762.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13762.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(7356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13763.rows), (8232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13764.rows), (8268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13765.rows), (8271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13766.rows), (10483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13767.rows), (10797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13768.rows), (10992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13769.rows), (11021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13770.rows), (11035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13771.rows), (11052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13772.rows), (11063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13773.rows), (11126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13774.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13774.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(11210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13775.rows), (11293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13776.rows), (11362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13777.rows), (12871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13778.rows), (12872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13779.rows), (13152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13780.rows), (13351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13781.rows), (14913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13782.rows), (15654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13783.rows), (15868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13784.rows), (15944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13785.rows), (15963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13786.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13786.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(15969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13787.rows), (16761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13788.rows), (17913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13789.rows), (17919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13790.rows), (17968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13791.rows), (3084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13792.rows), (3251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13793.rows), (3256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13794.rows), (10545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13795.rows), (10808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13796.rows), (17355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13797.rows), (17382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13798.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13798.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(17885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13799.rows), (18060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13800.rows), (18102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13801.rows), (6090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13802.rows), (6478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13803.rows), (6480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13804.rows), (6588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13805.rows), (6617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13806.rows), (6710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13807.rows), (7594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13808.rows), (8275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13809.rows), (11006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13810.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13810.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(11190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13811.rows), (11457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13812.rows), (11906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13813.rows), (11907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13814.rows), (11991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13815.rows), (11994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13816.rows), (11995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13817.rows), (12027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13818.rows), (12030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13819.rows), (12031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13820.rows), (12104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13821.rows), (12105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13822.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13822.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(12111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13823.rows), (12112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13824.rows), (12114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13825.rows), (12134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13826.rows), (12137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13827.rows), (12138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13828.rows), (12285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13829.rows), (12288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13830.rows), (12289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13831.rows), (12293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13832.rows), (12357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13833.rows), (12470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13834.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13834.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(12472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13835.rows), (12479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13836.rows), (12666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13837.rows), (12991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13838.rows), (12992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13839.rows), (13571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13840.rows), (13682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13841.rows), (15677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13842.rows), (17322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13843.rows), (11148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13844.rows), (11998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13845.rows), (12002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13846.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13846.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(12015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13847.rows), (12024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13848.rows), (12208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13849.rows), (12210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13850.rows), (12266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13851.rows), (12281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13852.rows), (12282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13853.rows), (12300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13854.rows), (12352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13855.rows), (12603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13856.rows), (13594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13857.rows), (17805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13858.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13858.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(18050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13859.rows), (18618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13860.rows), (3761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13861.rows), (8651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13862.rows), (13015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13863.rows), (13016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13864.rows), (12893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13865.rows), (9323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13866.rows), (10008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13867.rows), (4262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13868.rows), (4493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13869.rows), (7271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13870.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13870.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(7413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13871.rows), (7414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13872.rows), (7701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13873.rows), (7722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13874.rows), (7868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13875.rows), (7974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13876.rows), (7283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13877.rows), (7683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13878.rows), (7709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13879.rows), (7972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13880.rows), (9910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13881.rows), (3544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13882.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13882.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(9707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13883.rows), (4023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13884.rows), (4709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13885.rows), (4864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13886.rows), (16574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13887.rows), (4212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13888.rows), (15652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13889.rows), (3627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13890.rows), (7274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13891.rows), (7396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13892.rows), (7408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13893.rows), (7528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13894.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13894.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(4119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13895.rows), (18586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13896.rows), (8086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13897.rows), (8091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13898.rows), (17492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13899.rows), (17657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13900.rows), (3889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13901.rows), (9353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13902.rows), (4398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13903.rows), (2634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13904.rows), (4956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13905.rows), (12877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13906.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13906.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(13180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13907.rows), (6386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13908.rows), (6547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13909.rows), (11912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13910.rows), (13572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13911.rows), (15613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13912.rows), (11859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13913.rows), (11862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13914.rows), (11879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13915.rows), (11880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13916.rows), (14607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13917.rows), (14837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13918.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13918.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(10439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13919.rows), (10468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13920.rows), (2573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13921.rows), (14870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13922.rows), (10605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13923.rows), (11043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13924.rows), (11064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13925.rows), (11305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13926.rows), (9793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13927.rows), (2625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13928.rows), (13324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13929.rows), (13978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13930.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13930.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(9800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13931.rows), (3097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13932.rows), (9256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13933.rows), (9998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13934.rows), (13469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13935.rows), (13474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13936.rows), (9562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13937.rows), (10015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13938.rows), (2997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13939.rows), (3255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13940.rows), (9327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13941.rows), (11420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13942.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13942.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(12878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13943.rows), (10722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13944.rows), (12081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13945.rows), (12145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13946.rows), (12166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13947.rows), (12359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13948.rows), (12406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13949.rows), (12482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13950.rows), (13036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13951.rows), (13000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13952.rows), (18027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13953.rows), (7020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13954.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13954.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(18017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13955.rows), (18059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13956.rows), (9859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13957.rows), (9253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13958.rows), (9975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13959.rows), (9757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13960.rows), (2591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13961.rows), (2595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13962.rows), (3605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13963.rows), (3841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13964.rows), (4964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13965.rows), (10713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13966.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13966.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(17392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13967.rows), (17409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13968.rows), (10728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13969.rows), (15933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13970.rows), (8562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13971.rows), (17252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13972.rows), (10836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13973.rows), (10844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13974.rows), (4725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13975.rows), (4727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13976.rows), (4728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13977.rows), (4733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13978.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13978.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(4738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13979.rows), (7051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13980.rows), (16739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13981.rows), (7598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13982.rows), (7608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13983.rows), (7646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13984.rows), (7764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13985.rows), (7774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13986.rows), (7783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13987.rows), (7922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13988.rows), (9219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13989.rows), (17257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13990.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13990.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(2652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13991.rows), (2665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13992.rows), (4716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13993.rows), (6458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13994.rows), (10854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13995.rows), (2738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13996.rows), (2990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13997.rows), (3000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13998.rows), (4713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13999.rows), (4954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14000.rows), (15881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14001.rows), (15577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14002.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14002.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(15675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14003.rows), (9442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14004.rows), (6384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14005.rows), (6385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14006.rows), (6390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14007.rows), (6397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14008.rows), (6457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14009.rows), (2740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14010.rows), (2741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14011.rows), (13526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14012.rows), (10017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14013.rows), (17297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14014.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14014.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(17202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14015.rows), (4643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14016.rows), (7367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14017.rows), (7891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14018.rows), (7894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14019.rows), (6687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14020.rows), (6688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14021.rows), (7605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14022.rows), (7760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14023.rows), (7906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14024.rows), (7918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14025.rows), (7996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14026.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14026.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(7909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14027.rows), (2879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14028.rows), (3482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14029.rows), (4477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14030.rows), (5093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14031.rows), (5548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14032.rows), (5564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14033.rows), (5833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14034.rows), (4851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14035.rows), (5372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14036.rows), (5533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14037.rows), (6961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14038.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14038.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(5534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14039.rows), (3634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14040.rows), (4147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14041.rows), (5499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14042.rows), (5852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14043.rows), (5520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14044.rows), (9453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14045.rows), (3468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14046.rows), (3629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14047.rows), (13117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14048.rows), (13129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14049.rows), (3003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14050.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14050.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(4672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14051.rows), (7313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14052.rows), (7379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14053.rows), (7449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14054.rows), (8186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14055.rows), (10460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14056.rows), (15883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14057.rows), (10394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14058.rows), (15886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14059.rows), (17241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14060.rows), (6562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14061.rows), (6584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14062.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14062.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(6591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14063.rows), (6776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14064.rows), (6777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14065.rows), (7797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14066.rows), (7903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14067.rows), (12662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14068.rows), (6485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14069.rows), (9038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14070.rows), (17178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14071.rows), (10490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14072.rows), (8227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14073.rows), (10479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14074.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14074.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(10480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14075.rows), (2646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14076.rows), (8519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14077.rows), (13197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14078.rows), (8454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14079.rows), (8613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14080.rows), (14404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14081.rows), (14868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14082.rows), (10850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14083.rows), (14372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14084.rows), (18045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14085.rows), (18105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14086.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14086.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(6482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14087.rows), (6577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14088.rows), (6578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14089.rows), (6782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14090.rows), (8749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14091.rows), (11905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14092.rows), (12740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14093.rows), (12819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14094.rows), (13737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14095.rows), (11922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14096.rows), (12756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14097.rows), (6088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14098.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14098.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(10006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14099.rows), (9884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14100.rows), (9656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14101.rows), (9706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14102.rows), (5772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14103.rows), (9703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14104.rows), (10921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14105.rows), (10922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14106.rows), (4118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14107.rows), (5098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14108.rows), (5411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14109.rows), (17680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14110.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14110.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(9760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14111.rows), (9452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14112.rows), (9987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14113.rows), (9429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14114.rows), (2572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14115.rows), (3138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14116.rows), (14877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14117.rows), (15913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14118.rows), (9979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14119.rows), (10907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14120.rows), (10908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14121.rows), (13244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14122.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14122.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(13402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14123.rows), (17148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14124.rows), (9049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14125.rows), (13304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14126.rows), (17300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14127.rows), (17314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14128.rows), (2664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14129.rows), (9538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14130.rows), (10676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14131.rows), (12848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14132.rows), (12851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14133.rows), (12852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14134.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14134.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(13741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14135.rows), (13805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14136.rows), (13834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14137.rows), (13854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14138.rows), (14035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14139.rows), (14923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14140.rows), (15748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14141.rows), (15980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14142.rows), (10609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14143.rows), (15835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14144.rows), (15843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14145.rows), (17366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14146.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14146.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(17385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14147.rows), (17417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14148.rows), (17431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14149.rows), (17483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14150.rows), (3434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14151.rows), (6332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14152.rows), (6383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14153.rows), (10696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14154.rows), (10790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14155.rows), (11180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14156.rows), (11338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14157.rows), (12767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14158.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14158.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(12895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14159.rows), (12996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14160.rows), (13623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14161.rows), (13663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14162.rows), (13668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14163.rows), (13681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14164.rows), (13736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14165.rows), (13857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14166.rows), (13877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14167.rows), (17509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14168.rows), (18547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14169.rows), (11857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14170.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14170.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(12047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14171.rows), (13628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14172.rows), (13915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14173.rows), (5389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14174.rows), (12619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14175.rows), (8643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14176.rows), (17185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14177.rows), (8568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14178.rows), (5706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14179.rows), (8791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14180.rows), (11203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14181.rows), (11354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14182.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14182.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(11446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14183.rows), (11449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14184.rows), (9916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14185.rows), (8341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14186.rows), (8451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14187.rows), (16398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14188.rows), (10253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14189.rows), (17286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14190.rows), (13186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14191.rows), (17280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14192.rows), (17308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14193.rows), (9378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14194.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14194.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(8604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14195.rows), (13227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14196.rows), (7229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14197.rows), (10524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14198.rows), (10528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14199.rows), (10583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14200.rows), (11343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14201.rows), (11429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14202.rows), (13836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14203.rows), (10782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14204.rows), (17452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14205.rows), (17585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14206.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14206.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(6581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14207.rows), (8744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14208.rows), (12109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14209.rows), (12286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14210.rows), (17450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14211.rows), (12946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14212.rows), (4379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14213.rows), (8645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14214.rows), (8648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14215.rows), (8717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14216.rows), (8654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14217.rows), (8657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14218.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14218.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(8661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14219.rows), (8713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14220.rows), (4718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14221.rows), (4847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14222.rows), (4863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14223.rows), (4946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14224.rows), (7307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14225.rows), (7443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14226.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14226.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover13715To14227

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
