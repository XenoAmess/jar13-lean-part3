module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05854To05866
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05866To05878
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05878To05890
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05890To05902
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05902To05914
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05914To05926
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05926To05938
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05938To05950
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05950To05962
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05962To05974
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05974To05986
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05986To05998
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05998To06010
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06010To06022
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06022To06034
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06034To06046
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06046To06058
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06058To06070
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06070To06082
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06082To06094
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06094To06106
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06106To06118
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06118To06130
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06130To06142
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06142To06154
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06154To06166
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06166To06178
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06178To06190
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06190To06202
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06202To06214
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06214To06226
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06226To06238
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06238To06250
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06250To06262
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06262To06274
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06274To06286
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06286To06298
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06298To06310
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06310To06322
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06322To06334
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06334To06346
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06346To06358
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt06358To06366

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover05854To06366

namespace Group000

def models : List (Nat × Rows) := [(3106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05854.rows), (3110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05855.rows), (3111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05856.rows), (3114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05857.rows), (3115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05858.rows), (3116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05859.rows), (3118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05860.rows), (3119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05861.rows), (3120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05862.rows), (3122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05863.rows), (3128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05864.rows), (3131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05865.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05865.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(3135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05866.rows), (3136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05867.rows), (3260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05868.rows), (3263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05869.rows), (3266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05870.rows), (3267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05871.rows), (3273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05872.rows), (3283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05873.rows), (3381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05874.rows), (3443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05875.rows), (3444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05876.rows), (3445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05877.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05877.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(3448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05878.rows), (3450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05879.rows), (3455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05880.rows), (3456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05881.rows), (3458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05882.rows), (3471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05883.rows), (3616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05884.rows), (3617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05885.rows), (3624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05886.rows), (3632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05887.rows), (3639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05888.rows), (3644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05889.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05889.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(3853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05890.rows), (4109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05891.rows), (4113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05892.rows), (4122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05893.rows), (4123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05894.rows), (4126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05895.rows), (4134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05896.rows), (4143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05897.rows), (4328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05898.rows), (4339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05899.rows), (4825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05900.rows), (4936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05901.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05901.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(4938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05902.rows), (4948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05903.rows), (4960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05904.rows), (5545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05905.rows), (5547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05906.rows), (5550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05907.rows), (5553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05908.rows), (5761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05909.rows), (5767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05910.rows), (6359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05911.rows), (6648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05912.rows), (6692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05913.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05913.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(6735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05914.rows), (6750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05915.rows), (6754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05916.rows), (6771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05917.rows), (6799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05918.rows), (6802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05919.rows), (6803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05920.rows), (6806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05921.rows), (6810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05922.rows), (6854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05923.rows), (6856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05924.rows), (6867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05925.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05925.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(6886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05926.rows), (6894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05927.rows), (6900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05928.rows), (6904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05929.rows), (6905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05930.rows), (6909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05931.rows), (6910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05932.rows), (6911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05933.rows), (6912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05934.rows), (6913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05935.rows), (6962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05936.rows), (6965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05937.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05937.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(6966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05938.rows), (6969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05939.rows), (6971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05940.rows), (6973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05941.rows), (6974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05942.rows), (6992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05943.rows), (7094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05944.rows), (7098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05945.rows), (7099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05946.rows), (7103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05947.rows), (7106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05948.rows), (7107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05949.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05949.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(7112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05950.rows), (7115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05951.rows), (7116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05952.rows), (7117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05953.rows), (7118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05954.rows), (7124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05955.rows), (7133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05956.rows), (7241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05957.rows), (7244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05958.rows), (7245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05959.rows), (7246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05960.rows), (7248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05961.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05961.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(7250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05962.rows), (7255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05963.rows), (7258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05964.rows), (7261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05965.rows), (7262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05966.rows), (7272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05967.rows), (7279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05968.rows), (7282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05969.rows), (7326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05970.rows), (7333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05971.rows), (7391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05972.rows), (7394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05973.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05973.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(7401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05974.rows), (7405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05975.rows), (7412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05976.rows), (7416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05977.rows), (7465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05978.rows), (7472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05979.rows), (7475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05980.rows), (7482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05981.rows), (7500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05982.rows), (7503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05983.rows), (7505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05984.rows), (7506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05985.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05985.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(7512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05986.rows), (7513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05987.rows), (7517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05988.rows), (7531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05989.rows), (7534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05990.rows), (7540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05991.rows), (7629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05992.rows), (7660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05993.rows), (7663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05994.rows), (7670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05995.rows), (7674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05996.rows), (7678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05997.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05997.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(7681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05998.rows), (7688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05999.rows), (7692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06000.rows), (7696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06001.rows), (7699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06002.rows), (7710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06003.rows), (7724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06004.rows), (7833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06005.rows), (7843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06006.rows), (7867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06007.rows), (7953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06008.rows), (7960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06009.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06009.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(7971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06010.rows), (8167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06011.rows), (8221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06012.rows), (8222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06013.rows), (8301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06014.rows), (8304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06015.rows), (8556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06016.rows), (8674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06017.rows), (8694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06018.rows), (8763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06019.rows), (8771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06020.rows), (8807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06021.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06021.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(9295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06022.rows), (9399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06023.rows), (9401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06024.rows), (9459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06025.rows), (9532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06026.rows), (9537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06027.rows), (9554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06028.rows), (9629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06029.rows), (9637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06030.rows), (9777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06031.rows), (10036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06032.rows), (10422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06033.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06033.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(10900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06034.rows), (10906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06035.rows), (10910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06036.rows), (10979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06037.rows), (11029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06038.rows), (11112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06039.rows), (11451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06040.rows), (11633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06041.rows), (11965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06042.rows), (12023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06043.rows), (12092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06044.rows), (12116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06045.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06045.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(12129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06046.rows), (12156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06047.rows), (12190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06048.rows), (12192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06049.rows), (12212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06050.rows), (12338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06051.rows), (12377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06052.rows), (12418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06053.rows), (12432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06054.rows), (12453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06055.rows), (12653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06056.rows), (12683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06057.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06057.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(12783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06058.rows), (12902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06059.rows), (12976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06060.rows), (13005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06061.rows), (13008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06062.rows), (13039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06063.rows), (13279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06064.rows), (13498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06065.rows), (13500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06066.rows), (13503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06067.rows), (13504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06068.rows), (13542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06069.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06069.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(13610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06070.rows), (13796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06071.rows), (13850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06072.rows), (13885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06073.rows), (13895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06074.rows), (13937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06075.rows), (13945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06076.rows), (13995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06077.rows), (14027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06078.rows), (17192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06079.rows), (17201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06080.rows), (17225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06081.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06081.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(17832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06082.rows), (17960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06083.rows), (16333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06084.rows), (17102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06085.rows), (8829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06086.rows), (17108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06087.rows), (15203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06088.rows), (16209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06089.rows), (16681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06090.rows), (16851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06091.rows), (14491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06092.rows), (16589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06093.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06093.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(8105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06094.rows), (8120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06095.rows), (8121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06096.rows), (8825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06097.rows), (8841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06098.rows), (8842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06099.rows), (8843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06100.rows), (8927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06101.rows), (10105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06102.rows), (10129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06103.rows), (10134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06104.rows), (10179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06105.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06105.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(10240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06106.rows), (13070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06107.rows), (14115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06108.rows), (14320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06109.rows), (14405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06110.rows), (14503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06111.rows), (14525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06112.rows), (14582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06113.rows), (14742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06114.rows), (14746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06115.rows), (15175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06116.rows), (15357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06117.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06117.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(15371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06118.rows), (15373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06119.rows), (15378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06120.rows), (15380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06121.rows), (15390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06122.rows), (15403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06123.rows), (15433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06124.rows), (15682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06125.rows), (15716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06126.rows), (15765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06127.rows), (15766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06128.rows), (15782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06129.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06129.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(16138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06130.rows), (16509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06131.rows), (16512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06132.rows), (16577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06133.rows), (16610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06134.rows), (16611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06135.rows), (16619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06136.rows), (16625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06137.rows), (16671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06138.rows), (16684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06139.rows), (16809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06140.rows), (16817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06141.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06141.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(16831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06142.rows), (16832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06143.rows), (16839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06144.rows), (16840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06145.rows), (16873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06146.rows), (17759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06147.rows), (18369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06148.rows), (18761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06149.rows), (18820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06150.rows), (4614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06151.rows), (2758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06152.rows), (2776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06153.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06153.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(2778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06154.rows), (3091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06155.rows), (3446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06156.rows), (3665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06157.rows), (4110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06158.rows), (4117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06159.rows), (4125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06160.rows), (4319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06161.rows), (4952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06162.rows), (6363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06163.rows), (6807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06164.rows), (6842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06165.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06165.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(6930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06166.rows), (6942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06167.rows), (7034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06168.rows), (7109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06169.rows), (7135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06170.rows), (7669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06171.rows), (8265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06172.rows), (8636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06173.rows), (8672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06174.rows), (8681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06175.rows), (8689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06176.rows), (8762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06177.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06177.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(8765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06178.rows), (8770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06179.rows), (8775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06180.rows), (8777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06181.rows), (9411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06182.rows), (12072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06183.rows), (12153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06184.rows), (12495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06185.rows), (12515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06186.rows), (12585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06187.rows), (12686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06188.rows), (12865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06189.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06189.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(12923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06190.rows), (12966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06191.rows), (12969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06192.rows), (13041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06193.rows), (13942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06194.rows), (13988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06195.rows), (14029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06196.rows), (17230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06197.rows), (18225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06198.rows), (18654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06199.rows), (16090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06200.rows), (8126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06201.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06201.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(15586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06202.rows), (16489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06203.rows), (16498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06204.rows), (16566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06205.rows), (15648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06206.rows), (18122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06207.rows), (10127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06208.rows), (14609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06209.rows), (15260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06210.rows), (15406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06211.rows), (16519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06212.rows), (18388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06213.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06213.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(18730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06214.rows), (18797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06215.rows), (903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06216.rows), (1509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06217.rows), (1676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06218.rows), (1374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06219.rows), (1543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06220.rows), (1686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06221.rows), (16850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06222.rows), (15680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06223.rows), (8820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06224.rows), (17092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06225.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06225.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(1270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06226.rows), (8861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06227.rows), (8862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06228.rows), (17060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06229.rows), (437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06230.rows), (445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06231.rows), (491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06232.rows), (1569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06233.rows), (15541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06234.rows), (16380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06235.rows), (16675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06236.rows), (17097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06237.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06237.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(16736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06238.rows), (17764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06239.rows), (2542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06240.rows), (2578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06241.rows), (2583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06242.rows), (2585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06243.rows), (2638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06244.rows), (2674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06245.rows), (2689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06246.rows), (2690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06247.rows), (2786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06248.rows), (2792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06249.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06249.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(2840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06250.rows), (3075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06251.rows), (3247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06252.rows), (3593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06253.rows), (3597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06254.rows), (4106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06255.rows), (4108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06256.rows), (4111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06257.rows), (4115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06258.rows), (4116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06259.rows), (4315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06260.rows), (4316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06261.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06261.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(4317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06262.rows), (4318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06263.rows), (4327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06264.rows), (4331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06265.rows), (4620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06266.rows), (4629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06267.rows), (4703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06268.rows), (6078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06269.rows), (6358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06270.rows), (6361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06271.rows), (6412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06272.rows), (6494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06273.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06273.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(6650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06274.rows), (6661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06275.rows), (6662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06276.rows), (6674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06277.rows), (6722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06278.rows), (6741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06279.rows), (6762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06280.rows), (6778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06281.rows), (6785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06282.rows), (6823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06283.rows), (6838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06284.rows), (6877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06285.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06285.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(6891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06286.rows), (7024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06287.rows), (7038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06288.rows), (7039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06289.rows), (7040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06290.rows), (7053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06291.rows), (7065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06292.rows), (7161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06293.rows), (7587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06294.rows), (7588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06295.rows), (7915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06296.rows), (8172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06297.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06297.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(8263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06298.rows), (8351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06299.rows), (8370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06300.rows), (8492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06301.rows), (8525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06302.rows), (8546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06303.rows), (8559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06304.rows), (8627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06305.rows), (8664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06306.rows), (8669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06307.rows), (8679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06308.rows), (8687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06309.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06309.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(8691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06310.rows), (8699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06311.rows), (8701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06312.rows), (8766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06313.rows), (8767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06314.rows), (8773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06315.rows), (8774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06316.rows), (8816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06317.rows), (8827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06318.rows), (8840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06319.rows), (8860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06320.rows), (9182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06321.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06321.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(9271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06322.rows), (9406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06323.rows), (9533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06324.rows), (9541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06325.rows), (9542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06326.rows), (9548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06327.rows), (9630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06328.rows), (9634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06329.rows), (9778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06330.rows), (9783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06331.rows), (10005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06332.rows), (10122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06333.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06333.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(10124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06334.rows), (10125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06335.rows), (10128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06336.rows), (10152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06337.rows), (10155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06338.rows), (10163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06339.rows), (10168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06340.rows), (10177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06341.rows), (10196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06342.rows), (10654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06343.rows), (10656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06344.rows), (10721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06345.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06345.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(10795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06346.rows), (10830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06347.rows), (10901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06348.rows), (10911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06349.rows), (10919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06350.rows), (10928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06351.rows), (10929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06352.rows), (10931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06353.rows), (10937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06354.rows), (10995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06355.rows), (11028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06356.rows), (11089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06357.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06357.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(11111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06358.rows), (11136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06359.rows), (11278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06360.rows), (11299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06361.rows), (11456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06362.rows), (11549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06363.rows), (11594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06364.rows), (11866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06365.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart06365.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover05854To06366

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
