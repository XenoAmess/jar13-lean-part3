module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06878To06890
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06890To06902
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06902To06914
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06914To06926
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06926To06938
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06938To06950
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06950To06962
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06962To06974
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06974To06986
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06986To06998
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06998To07010
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07010To07022
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07022To07034
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07034To07046
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07046To07058
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07058To07070
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07070To07082
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07082To07094
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07094To07106
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07106To07118
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07118To07130
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07130To07142
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07142To07154
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07154To07166
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07166To07178
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07178To07190
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07190To07202
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07202To07214
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07214To07226
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07226To07238
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07238To07250
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07250To07262
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07262To07274
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07274To07286
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07286To07298
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07298To07310
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07310To07322
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07322To07334
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07334To07346
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07346To07358
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07358To07370
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07370To07382
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt07382To07390

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover06878To07390

namespace Group000

def models : List (Nat × Rows) := [(8768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06878.rows), (8772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06879.rows), (9215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06880.rows), (9305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06881.rows), (9404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06882.rows), (9421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06883.rows), (9536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06884.rows), (9540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06885.rows), (9544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06886.rows), (9545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06887.rows), (9550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06888.rows), (9551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06889.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06889.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(9558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06890.rows), (9564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06891.rows), (9568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06892.rows), (9569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06893.rows), (9628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06894.rows), (9649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06895.rows), (9663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06896.rows), (9666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06897.rows), (9667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06898.rows), (9670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06899.rows), (9810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06900.rows), (9976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06901.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06901.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(10749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06902.rows), (10981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06903.rows), (11296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06904.rows), (11854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06905.rows), (12277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06906.rows), (12347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06907.rows), (12696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06908.rows), (12705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06909.rows), (12710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06910.rows), (12713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06911.rows), (12714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06912.rows), (12732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06913.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06913.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(12734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06914.rows), (12735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06915.rows), (12746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06916.rows), (12749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06917.rows), (12760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06918.rows), (12763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06919.rows), (12794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06920.rows), (12796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06921.rows), (12797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06922.rows), (12798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06923.rows), (12808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06924.rows), (12809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06925.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06925.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(12826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06926.rows), (12828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06927.rows), (12829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06928.rows), (12854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06929.rows), (12857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06930.rows), (12867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06931.rows), (12882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06932.rows), (12909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06933.rows), (12910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06934.rows), (12931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06935.rows), (12956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06936.rows), (12957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06937.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06937.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(12972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06938.rows), (12973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06939.rows), (13002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06940.rows), (13011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06941.rows), (13048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06942.rows), (13344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06943.rows), (13346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06944.rows), (13391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06945.rows), (13399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06946.rows), (13615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06947.rows), (13632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06948.rows), (13654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06949.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06949.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(13655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06950.rows), (13675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06951.rows), (13677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06952.rows), (13691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06953.rows), (13694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06954.rows), (13709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06955.rows), (13712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06956.rows), (13753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06957.rows), (13755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06958.rows), (13757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06959.rows), (13758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06960.rows), (13762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06961.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06961.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(13767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06962.rows), (13768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06963.rows), (13790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06964.rows), (13793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06965.rows), (13799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06966.rows), (13820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06967.rows), (13881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06968.rows), (13882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06969.rows), (13883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06970.rows), (13894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06971.rows), (13898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06972.rows), (13935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06973.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06973.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(13950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06974.rows), (13951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06975.rows), (14432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06976.rows), (14816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06977.rows), (17935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06978.rows), (17940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06979.rows), (17964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06980.rows), (18078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06981.rows), (18198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06982.rows), (18209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06983.rows), (18211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06984.rows), (18652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06985.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06985.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06986.rows), (997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06987.rows), (17093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06988.rows), (17100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06989.rows), (16722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06990.rows), (16891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06991.rows), (14089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06992.rows), (18304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06993.rows), (10087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06994.rows), (15411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06995.rows), (17099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06996.rows), (17757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06997.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06997.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(17789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06998.rows), (18347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06999.rows), (1207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07000.rows), (1215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07001.rows), (926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07002.rows), (1210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07003.rows), (1230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07004.rows), (1246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07005.rows), (1280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07006.rows), (1545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07007.rows), (1540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07008.rows), (1224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07009.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07009.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(15545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07010.rows), (16518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07011.rows), (17042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07012.rows), (15546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07013.rows), (15635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07014.rows), (16471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07015.rows), (16475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07016.rows), (16482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07017.rows), (17107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07018.rows), (16213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07019.rows), (16484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07020.rows), (18399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07021.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07021.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(18438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07022.rows), (18684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07023.rows), (18861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07024.rows), (18929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07025.rows), (8101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07026.rows), (18881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07027.rows), (2622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07028.rows), (2676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07029.rows), (3077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07030.rows), (3601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07031.rows), (4329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07032.rows), (4623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07033.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07033.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(4927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07034.rows), (5035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07035.rows), (5385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07036.rows), (6613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07037.rows), (6712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07038.rows), (6764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07039.rows), (6934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07040.rows), (7011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07041.rows), (7017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07042.rows), (7154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07043.rows), (7378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07044.rows), (8100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07045.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07045.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(8264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07046.rows), (8686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07047.rows), (8755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07048.rows), (8818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07049.rows), (9171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07050.rows), (9220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07051.rows), (9267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07052.rows), (9636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07053.rows), (9640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07054.rows), (9785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07055.rows), (9982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07056.rows), (10079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07057.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07057.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(10095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07058.rows), (10591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07059.rows), (11279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07060.rows), (12017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07061.rows), (12269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07062.rows), (12810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07063.rows), (12832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07064.rows), (12929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07065.rows), (13046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07066.rows), (13640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07067.rows), (13695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07068.rows), (13732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07069.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07069.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(14389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07070.rows), (14390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07071.rows), (14520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07072.rows), (14690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07073.rows), (15185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07074.rows), (15187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07075.rows), (15206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07076.rows), (15222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07077.rows), (15252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07078.rows), (15387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07079.rows), (15395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07080.rows), (15421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07081.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07081.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(15457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07082.rows), (15509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07083.rows), (15515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07084.rows), (15519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07085.rows), (15544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07086.rows), (15548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07087.rows), (15552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07088.rows), (15582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07089.rows), (16176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07090.rows), (16193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07091.rows), (16296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07092.rows), (16311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07093.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07093.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(16350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07094.rows), (16378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07095.rows), (16447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07096.rows), (16453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07097.rows), (16481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07098.rows), (16486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07099.rows), (16608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07100.rows), (16668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07101.rows), (16669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07102.rows), (16718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07103.rows), (16799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07104.rows), (16811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07105.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07105.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(16845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07106.rows), (16849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07107.rows), (16969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07108.rows), (16971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07109.rows), (17732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07110.rows), (17852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07111.rows), (17971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07112.rows), (18031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07113.rows), (18063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07114.rows), (18167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07115.rows), (18386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07116.rows), (18495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07117.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07117.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(18643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07118.rows), (18748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07119.rows), (18864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07120.rows), (18878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07121.rows), (18879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07122.rows), (1001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07123.rows), (758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07124.rows), (985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07125.rows), (1633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07126.rows), (1671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07127.rows), (1378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07128.rows), (1642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07129.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07129.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07130.rows), (1014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07131.rows), (611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07132.rows), (8819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07133.rows), (1644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07134.rows), (17051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07135.rows), (1402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07136.rows), (17785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07137.rows), (16465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07138.rows), (16268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07139.rows), (10065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07140.rows), (15186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07141.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07141.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(15497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07142.rows), (18317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07143.rows), (4609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07144.rows), (2519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07145.rows), (2553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07146.rows), (2558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07147.rows), (2561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07148.rows), (2619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07149.rows), (3007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07150.rows), (6352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07151.rows), (6353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07152.rows), (6408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07153.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07153.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(6437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07154.rows), (6488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07155.rows), (6605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07156.rows), (6607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07157.rows), (6611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07158.rows), (6704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07159.rows), (6705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07160.rows), (6706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07161.rows), (6708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07162.rows), (6709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07163.rows), (6711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07164.rows), (6716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07165.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07165.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(6816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07166.rows), (6817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07167.rows), (6876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07168.rows), (7008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07169.rows), (7015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07170.rows), (7144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07171.rows), (7571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07172.rows), (8386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07173.rows), (8523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07174.rows), (9118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07175.rows), (9125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07176.rows), (9170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07177.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07177.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(9178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07178.rows), (9250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07179.rows), (9342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07180.rows), (9370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07181.rows), (9376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07182.rows), (9393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07183.rows), (9510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07184.rows), (9523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07185.rows), (9528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07186.rows), (9971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07187.rows), (10360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07188.rows), (10368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07189.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07189.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(10378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07190.rows), (10416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07191.rows), (10417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07192.rows), (10458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07193.rows), (10570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07194.rows), (10590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07195.rows), (10614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07196.rows), (10649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07197.rows), (10874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07198.rows), (10876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07199.rows), (10884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07200.rows), (10890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07201.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07201.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(10893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07202.rows), (10924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07203.rows), (10963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07204.rows), (11023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07205.rows), (11082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07206.rows), (11085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07207.rows), (11087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07208.rows), (11101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07209.rows), (11253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07210.rows), (11262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07211.rows), (11390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07212.rows), (11876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07213.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07213.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(12074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07214.rows), (12775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07215.rows), (13166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07216.rows), (13349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07217.rows), (13352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07218.rows), (13368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07219.rows), (13540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07220.rows), (13541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07221.rows), (13551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07222.rows), (13621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07223.rows), (13638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07224.rows), (13641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07225.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07225.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(13643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07226.rows), (13705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07227.rows), (13738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07228.rows), (13912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07229.rows), (13913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07230.rows), (14260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07231.rows), (14271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07232.rows), (14274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07233.rows), (14304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07234.rows), (14310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07235.rows), (14360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07236.rows), (14375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07237.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07237.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(14380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07238.rows), (14384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07239.rows), (14385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07240.rows), (14386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07241.rows), (14387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07242.rows), (14427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07243.rows), (14433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07244.rows), (14437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07245.rows), (14518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07246.rows), (14736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07247.rows), (14737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07248.rows), (14885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07249.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07249.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(14886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07250.rows), (15759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07251.rows), (17213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07252.rows), (17218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07253.rows), (17219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07254.rows), (17233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07255.rows), (18012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07256.rows), (18125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07257.rows), (18142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07258.rows), (18194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07259.rows), (18208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07260.rows), (18735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07261.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07261.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07262.rows), (1714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07263.rows), (1397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07264.rows), (1697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07265.rows), (784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07266.rows), (1393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07267.rows), (15543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07268.rows), (18389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07269.rows), (18476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07270.rows), (2409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07271.rows), (16882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07272.rows), (18384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07273.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07273.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(18868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07274.rows), (16912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07275.rows), (10090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07276.rows), (10186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07277.rows), (14467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07278.rows), (15172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07279.rows), (15183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07280.rows), (15188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07281.rows), (15196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07282.rows), (15217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07283.rows), (15229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07284.rows), (15242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07285.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07285.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(15313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07286.rows), (16443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07287.rows), (16452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07288.rows), (16503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07289.rows), (16601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07290.rows), (16830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07291.rows), (16872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07292.rows), (16906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07293.rows), (16926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07294.rows), (16974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07295.rows), (17032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07296.rows), (17035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07297.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07297.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(17039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07298.rows), (17063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07299.rows), (17065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07300.rows), (17073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07301.rows), (18368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07302.rows), (18462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07303.rows), (18874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07304.rows), (2557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07305.rows), (2621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07306.rows), (6378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07307.rows), (6489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07308.rows), (6490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07309.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07309.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(6509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07310.rows), (7146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07311.rows), (8073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07312.rows), (9375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07313.rows), (9506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07314.rows), (9519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07315.rows), (9963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07316.rows), (10504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07317.rows), (10611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07318.rows), (10672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07319.rows), (10895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07320.rows), (10972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07321.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07321.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(12014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07322.rows), (12049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07323.rows), (14378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07324.rows), (14429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07325.rows), (14430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07326.rows), (14431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07327.rows), (14435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07328.rows), (14553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07329.rows), (14866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07330.rows), (16290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07331.rows), (18193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07332.rows), (18224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07333.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07333.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(18300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07334.rows), (18651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07335.rows), (18655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07336.rows), (16449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07337.rows), (15241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07338.rows), (15246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07339.rows), (16721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07340.rows), (16820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07341.rows), (18258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07342.rows), (18865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07343.rows), (1249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07344.rows), (1715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07345.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07345.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07346.rows), (388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07347.rows), (1444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07348.rows), (1541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07349.rows), (1693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07350.rows), (1698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07351.rows), (1713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07352.rows), (487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07353.rows), (4055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07354.rows), (4093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07355.rows), (4305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07356.rows), (4306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07357.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07357.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(4604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07358.rows), (4613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07359.rows), (4618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07360.rows), (3577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07361.rows), (4011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07362.rows), (965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07363.rows), (1130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07364.rows), (840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07365.rows), (942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07366.rows), (943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07367.rows), (978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07368.rows), (1236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07369.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07369.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(1464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07370.rows), (15535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07371.rows), (9268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07372.rows), (9974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07373.rows), (416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07374.rows), (1116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07375.rows), (1580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07376.rows), (1590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07377.rows), (599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07378.rows), (17053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07379.rows), (17040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07380.rows), (506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07381.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07381.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(1399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07382.rows), (16463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07383.rows), (17070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07384.rows), (18825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07385.rows), (17091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07386.rows), (18841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07387.rows), (10400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07388.rows), (10581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07389.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart07389.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover06878To07390

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
