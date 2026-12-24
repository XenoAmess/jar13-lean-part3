module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path14Model00

open Topology ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
set_option maxHeartbeats 0
set_option maxRecDepth 24000

def model00Rows : Rows := [7680, 5888, 8160, 8160, 8160, 5888, 7936, 0, 4096, 0, 0, 4608, 0]
private def model00Core : Rows := [3840, 2816, 4064, 4064, 4064, 2816, 3840, 0, 0, 0, 2304, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]

#print axioms model00Denies

end FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path14Model00
