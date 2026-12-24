module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000
public import ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof5MaximalOrdinaryThreeSourcePath00
open Topology ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
set_option maxHeartbeats 0
set_option maxRecDepth 24000

def model00Rows : Rows := [3840, 192, 192, 1824, 1824, 1536, 0, 0, 0, 0, 0, 768, 3872]
private def model00Core : Rows := [3840, 192, 192, 1824, 1824, 1536, 0, 0, 0, 0, 0, 768, 3872]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped
def model01Rows : Rows := [7936, 192, 192, 5920, 7968, 5632, 0, 0, 0, 0, 0, 4352, 0]
private def model01Core : Rows := [7936, 192, 192, 5920, 7968, 5632, 0, 0, 0, 0, 0, 4352, 0]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000.rows, true, [8, 6, 7, 9, 10, 5, 1, 2, 0, 4, 3, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped
def model02Rows : Rows := [1536, 192, 192, 1824, 3872, 1536, 0, 0, 0, 0, 0, 768, 3841]
private def model02Core : Rows := [96, 96, 912, 1936, 768, 0, 0, 0, 0, 0, 384, 1920]
private def model02Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model02Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001.rows, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped
def model03Rows : Rows := [7680, 192, 192, 5920, 7968, 1536, 0, 0, 4096, 0, 0, 4608, 0]
private def model03Core : Rows := [3840, 192, 192, 2848, 3872, 768, 0, 0, 0, 0, 2304, 0]
private def model03Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001.rows, false, [1, 2, 0, 4, 10, 6, 7, 9, 8, 11, 5, 3]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001.rows, ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [
  ⟨13,model00Rows,model00Denies⟩,
  ⟨13,model01Rows,model01Denies⟩,
  ⟨13,model02Rows,model02Denies⟩,
  ⟨13,model03Rows,model03Denies⟩
]

theorem count : models.length = 4 := by decide +kernel
#print axioms count

theorem denies {n : Nat} {rows : Rows} (listed : (n,rows) ∈ DenialModel.keys models)
    (order : StrictOrder n rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 :=
  DenialModel.forbids models listed order

#print axioms denies
end FiniteTopology.ThirteenElevenActualRoof5MaximalOrdinaryThreeSourcePath00
