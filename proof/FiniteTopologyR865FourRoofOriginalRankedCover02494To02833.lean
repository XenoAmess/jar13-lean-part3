module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02494To02506
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02506To02518
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02518To02530
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02530To02542
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02542To02554
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02554To02566
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02566To02578
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02578To02590
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02590To02602
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02602To02614
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02614To02626
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02626To02638
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02638To02650
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02650To02662
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02662To02674
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02674To02686
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02686To02698
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02698To02710
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02710To02722
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02722To02734
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02734To02746
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02746To02758
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02758To02770
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02770To02782
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02782To02794
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02794To02806
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02806To02818
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02818To02830
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02830To02833

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover02494To02833

namespace Group000

def models : List (Nat × Rows) := [(92, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02494.rows), (105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02495.rows), (172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02496.rows), (320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02497.rows), (432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02498.rows), (446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02499.rows), (474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02500.rows), (532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02501.rows), (684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02502.rows), (828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02503.rows), (986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02504.rows), (1103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02505.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02505.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(1113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02506.rows), (1237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02507.rows), (1275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02508.rows), (1377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02509.rows), (1383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02510.rows), (1386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02511.rows), (1407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02512.rows), (1414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02513.rows), (1418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02514.rows), (1443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02515.rows), (1459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02516.rows), (1461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02517.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02517.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(1524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02518.rows), (1529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02519.rows), (1537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02520.rows), (1546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02521.rows), (1567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02522.rows), (1643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02523.rows), (1653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02524.rows), (1661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02525.rows), (1708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02526.rows), (1710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02527.rows), (2182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02528.rows), (2403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02529.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02529.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(2527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02530.rows), (2580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02531.rows), (2584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02532.rows), (2600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02533.rows), (2635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02534.rows), (2645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02535.rows), (2655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02536.rows), (2916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02537.rows), (2958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02538.rows), (3076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02539.rows), (3079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02540.rows), (3082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02541.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02541.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(3174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02542.rows), (3253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02543.rows), (3254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02544.rows), (3376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02545.rows), (3377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02546.rows), (3426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02547.rows), (3432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02548.rows), (3436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02549.rows), (3599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02550.rows), (3603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02551.rows), (3604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02552.rows), (3611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02553.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02553.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(3837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02554.rows), (3840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02555.rows), (3846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02556.rows), (4257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02557.rows), (5695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02558.rows), (5860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02559.rows), (6056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02560.rows), (6313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02561.rows), (6333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02562.rows), (6337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02563.rows), (6338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02564.rows), (6343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02565.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02565.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(6508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02566.rows), (6609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02567.rows), (6614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02568.rows), (6615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02569.rows), (6616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02570.rows), (6677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02571.rows), (6713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02572.rows), (6718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02573.rows), (6766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02574.rows), (6783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02575.rows), (6825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02576.rows), (6835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02577.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02577.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(6839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02578.rows), (6841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02579.rows), (6878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02580.rows), (6922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02581.rows), (6943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02582.rows), (7010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02583.rows), (7013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02584.rows), (7054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02585.rows), (7145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02586.rows), (7151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02587.rows), (7363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02588.rows), (7424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02589.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02589.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(7578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02590.rows), (7739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02591.rows), (8010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02592.rows), (8011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02593.rows), (8013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02594.rows), (8030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02595.rows), (8043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02596.rows), (8064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02597.rows), (8067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02598.rows), (8160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02599.rows), (8170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02600.rows), (8196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02601.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02601.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(8274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02602.rows), (8364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02603.rows), (8422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02604.rows), (8424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02605.rows), (8427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02606.rows), (8436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02607.rows), (8440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02608.rows), (8463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02609.rows), (8488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02610.rows), (8491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02611.rows), (8495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02612.rows), (8497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02613.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02613.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(8551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02614.rows), (8567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02615.rows), (8589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02616.rows), (8590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02617.rows), (8623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02618.rows), (8629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02619.rows), (8638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02620.rows), (9119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02621.rows), (9127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02622.rows), (9147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02623.rows), (9154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02624.rows), (9287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02625.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02625.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(9289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02626.rows), (9387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02627.rows), (9392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02628.rows), (9402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02629.rows), (9413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02630.rows), (9526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02631.rows), (9530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02632.rows), (9543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02633.rows), (9608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02634.rows), (9627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02635.rows), (9643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02636.rows), (9653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02637.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02637.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(9668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02638.rows), (9669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02639.rows), (9755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02640.rows), (9758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02641.rows), (9772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02642.rows), (9773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02643.rows), (9788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02644.rows), (9815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02645.rows), (9854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02646.rows), (9903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02647.rows), (10369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02648.rows), (10374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02649.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02649.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(10379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02650.rows), (10390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02651.rows), (10478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02652.rows), (10506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02653.rows), (10510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02654.rows), (10522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02655.rows), (10574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02656.rows), (10576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02657.rows), (10577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02658.rows), (10584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02659.rows), (10593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02660.rows), (10594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02661.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02661.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(10595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02662.rows), (10596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02663.rows), (10600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02664.rows), (10606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02665.rows), (10615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02666.rows), (10620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02667.rows), (10629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02668.rows), (10650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02669.rows), (10653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02670.rows), (10674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02671.rows), (10683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02672.rows), (10684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02673.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02673.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(10719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02674.rows), (10769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02675.rows), (10773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02676.rows), (10779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02677.rows), (10828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02678.rows), (10829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02679.rows), (10843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02680.rows), (10879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02681.rows), (10885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02682.rows), (10886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02683.rows), (10887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02684.rows), (10892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02685.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02685.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(10894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02686.rows), (10896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02687.rows), (10925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02688.rows), (10935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02689.rows), (10943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02690.rows), (10964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02691.rows), (10968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02692.rows), (10974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02693.rows), (11017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02694.rows), (11024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02695.rows), (11041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02696.rows), (11053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02697.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02697.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(11055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02698.rows), (11057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02699.rows), (11086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02700.rows), (11095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02701.rows), (11117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02702.rows), (11255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02703.rows), (11337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02704.rows), (11491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02705.rows), (11855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02706.rows), (12013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02707.rows), (12036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02708.rows), (12729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02709.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02709.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(12753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02710.rows), (12884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02711.rows), (12938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02712.rows), (12942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02713.rows), (13160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02714.rows), (13175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02715.rows), (13208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02716.rows), (13240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02717.rows), (13265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02718.rows), (13273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02719.rows), (13350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02720.rows), (13385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02721.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02721.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(13425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02722.rows), (13552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02723.rows), (13560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02724.rows), (13658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02725.rows), (13662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02726.rows), (13667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02727.rows), (13671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02728.rows), (13680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02729.rows), (13706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02730.rows), (13707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02731.rows), (13756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02732.rows), (13778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02733.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02733.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(13791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02734.rows), (13792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02735.rows), (13803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02736.rows), (13824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02737.rows), (13826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02738.rows), (13835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02739.rows), (13849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02740.rows), (13862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02741.rows), (13874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02742.rows), (13971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02743.rows), (14248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02744.rows), (14286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02745.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02745.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(14287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02746.rows), (14319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02747.rows), (14443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02748.rows), (14580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02749.rows), (14797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02750.rows), (15736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02751.rows), (15762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02752.rows), (15815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02753.rows), (15820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02754.rows), (15878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02755.rows), (15932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02756.rows), (17214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02757.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02757.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(17215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02758.rows), (17216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02759.rows), (17220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02760.rows), (17221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02761.rows), (17244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02762.rows), (17249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02763.rows), (17264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02764.rows), (17370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02765.rows), (17442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02766.rows), (17912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02767.rows), (17941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02768.rows), (17954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02769.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02769.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(18014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02770.rows), (18130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02771.rows), (18136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02772.rows), (18139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02773.rows), (18159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02774.rows), (18160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02775.rows), (18176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02776.rows), (18178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02777.rows), (18195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02778.rows), (18196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02779.rows), (18197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02780.rows), (18210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02781.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02781.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(18214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02782.rows), (18234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02783.rows), (2569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02784.rows), (6652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02785.rows), (6787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02786.rows), (6789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02787.rows), (7041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02788.rows), (7066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02789.rows), (7077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02790.rows), (8066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02791.rows), (8074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02792.rows), (8391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02793.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02793.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(9610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02794.rows), (9625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02795.rows), (9798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02796.rows), (9855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02797.rows), (10821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02798.rows), (10967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02799.rows), (11004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02800.rows), (11019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02801.rows), (11192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02802.rows), (12010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02803.rows), (12780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02804.rows), (13430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02805.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02805.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(13445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02806.rows), (13722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02807.rows), (13784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02808.rows), (13800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02809.rows), (13970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02810.rows), (14107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02811.rows), (14261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02812.rows), (14262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02813.rows), (14313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02814.rows), (18168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02815.rows), (29, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02816.rows), (71, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02817.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02817.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(80, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02818.rows), (89, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02819.rows), (131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02820.rows), (159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02821.rows), (161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02822.rows), (176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02823.rows), (183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02824.rows), (184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02825.rows), (188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02826.rows), (232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02827.rows), (264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02828.rows), (270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02829.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02829.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02830.rows), (297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02831.rows), (299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02832.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02832.first_cover

end Group028

def models : List (Nat × Rows) := ((((Group000.models ++ (Group001.models ++ Group002.models)) ++ ((Group003.models ++ Group004.models) ++ (Group005.models ++ Group006.models))) ++ ((Group007.models ++ (Group008.models ++ Group009.models)) ++ ((Group010.models ++ Group011.models) ++ (Group012.models ++ Group013.models)))) ++ (((Group014.models ++ (Group015.models ++ Group016.models)) ++ ((Group017.models ++ Group018.models) ++ (Group019.models ++ Group020.models))) ++ (((Group021.models ++ Group022.models) ++ (Group023.models ++ Group024.models)) ++ ((Group025.models ++ Group026.models) ++ (Group027.models ++ Group028.models)))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions (DispositionBank.append Group001.dispositions Group002.dispositions)) (DispositionBank.append (DispositionBank.append Group003.dispositions Group004.dispositions) (DispositionBank.append Group005.dispositions Group006.dispositions))) (DispositionBank.append (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)) (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions Group013.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group014.dispositions (DispositionBank.append Group015.dispositions Group016.dispositions)) (DispositionBank.append (DispositionBank.append Group017.dispositions Group018.dispositions) (DispositionBank.append Group019.dispositions Group020.dispositions))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions Group024.dispositions)) (DispositionBank.append (DispositionBank.append Group025.dispositions Group026.dispositions) (DispositionBank.append Group027.dispositions Group028.dispositions)))))

theorem count : models.length = 339 := rfl

#print axioms complete
#print axioms count
end RankedCover02494To02833

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
