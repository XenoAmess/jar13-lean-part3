module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path38Model09

open Topology ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
set_option maxHeartbeats 0
set_option maxRecDepth 24000

def model09Rows : Rows := [6032, 8080, 8160, 8160, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model09Core : Rows := [6032, 8080, 8160, 8160, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]

#print axioms model09Denies

end FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path38Model09
