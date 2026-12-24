module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17131To17143
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17143To17155
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17155To17167
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17167To17179
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17179To17186

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover17131To17186

namespace Group000

def models : List (Nat × Rows) := [(16646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17131.rows), (18325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17132.rows), (15341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17133.rows), (14641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17134.rows), (13201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17135.rows), (15204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17136.rows), (16961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17137.rows), (17463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17138.rows), (16575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17139.rows), (13076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17140.rows), (17474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17141.rows), (18377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17142.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17142.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(18381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17143.rows), (16162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17144.rows), (18528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17145.rows), (18785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17146.rows), (15770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17147.rows), (16053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17148.rows), (18659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17149.rows), (16641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17150.rows), (10667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17151.rows), (17118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17152.rows), (17475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17153.rows), (13531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17154.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17154.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(15213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17155.rows), (9039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17156.rows), (8983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17157.rows), (17367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17158.rows), (18415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17159.rows), (14321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17160.rows), (15986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17161.rows), (18323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17162.rows), (16174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17163.rows), (17526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17164.rows), (17656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17165.rows), (15080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17166.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17166.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(15065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17167.rows), (18439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17168.rows), (9033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17169.rows), (8992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17170.rows), (18589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17171.rows), (14099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17172.rows), (14706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17173.rows), (17465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17174.rows), (13083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17175.rows), (16540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17176.rows), (17466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17177.rows), (17056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17178.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17178.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(18584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17179.rows), (17748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17180.rows), (11357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17181.rows), (15478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17182.rows), (16181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17183.rows), (14181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17184.rows), (15666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17185.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17185.first_cover

end Group004

def models : List (Nat × Rows) := ((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models)))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions)))

theorem count : models.length = 55 := rfl

#print axioms complete
#print axioms count
end RankedCover17131To17186

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
