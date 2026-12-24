module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path13Model06

open Topology ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
set_option maxHeartbeats 0
set_option maxRecDepth 24000

def model06Rows : Rows := [1536, 1792, 4064, 4064, 4064, 1792, 3840, 0, 0, 0, 0, 768, 3841]
private def model06Core : Rows := [896, 2032, 2032, 2032, 896, 1920, 0, 0, 0, 0, 384, 1920]
private def model06Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model06Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]

#print axioms model06Denies

end FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path13Model06
