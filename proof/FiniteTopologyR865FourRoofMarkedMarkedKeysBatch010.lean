module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial120
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial188
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial122
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial121
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial118
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial093
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial242
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial041
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial010
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial186
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial247

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch010
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path00Model11
def model11Rows : Rows := [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1792]
private def model11Core : Rows := [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1792]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial010.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial010.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial010.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path00Model11

namespace Path04Model01
def model01Rows : Rows := [1792, 1792, 1984, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model01Core : Rows := [896, 992, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model01Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model01Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path04Model01

namespace Path04Model02
def model02Rows : Rows := [1792, 1792, 1984, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3970]
private def model02Core : Rows := [896, 992, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model02Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path04Model02

namespace Path04Model04
def model04Rows : Rows := [1792, 1792, 4032, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model04Core : Rows := [896, 2016, 1008, 1008, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model04Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model04Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path04Model04

namespace Path04Model05
def model05Rows : Rows := [1792, 1792, 4032, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3970]
private def model05Core : Rows := [896, 2016, 1008, 1008, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model05Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path04Model05

namespace Path05Model00
def model00Rows : Rows := [1792, 7936, 6080, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model00Core : Rows := [896, 3968, 3008, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path05Model00

namespace Path05Model01
def model01Rows : Rows := [1792, 7936, 8128, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model01Core : Rows := [896, 3968, 4032, 3040, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial031.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path05Model01

namespace Path05Model08
def model08Rows : Rows := [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4068]
private def model08Core : Rows := [896, 960, 944, 2032, 896, 896, 0, 0, 0, 0, 944, 2032]
private def model08Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial041.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial041.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial041.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path05Model08

namespace Path06Model08
def model08Rows : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1792]
private def model08Core : Rows := [896, 960, 4064, 2976, 4064, 896, 0, 0, 0, 0, 2976, 896]
private def model08Steps : List (Fin 13 × Fin 13) := [(5,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial041.rows, false, [0, 1, 3, 2, 5, 11, 6, 7, 8, 9, 10, 4]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial041.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial041.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path06Model08

namespace Path07Model06
def model06Rows : Rows := [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4072]
private def model06Core : Rows := [896, 1984, 992, 1008, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model06Steps : List (Fin 13 × Fin 13) := [(3,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, false, [0, 2, 3, 11, 4, 5, 6, 7, 8, 9, 10, 1]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path07Model06

namespace Path07Model09
def model09Rows : Rows := [1792, 8064, 6080, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model09Core : Rows := [896, 3968, 3008, 4064, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, false, [0, 2, 4, 3, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial029.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path07Model09

namespace Path11Model09
def model09Rows : Rows := [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4066]
private def model09Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 944, 2032]
private def model09Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path11Model09

namespace Path14Model04
def model04Rows : Rows := [1792, 1984, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4066]
private def model04Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 944, 2032]
private def model04Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path14Model04

namespace Path14Model11
def model11Rows : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1792]
private def model11Core : Rows := [896, 4064, 3040, 3040, 4064, 896, 0, 0, 0, 0, 2976, 896]
private def model11Steps : List (Fin 13 × Fin 13) := [(5,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.rows, false, [0, 2, 3, 1, 5, 11, 6, 7, 8, 9, 10, 4]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial077.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path14Model11

namespace Path15Model04
def model04Rows : Rows := [1920, 1984, 1888, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4066]
private def model04Core : Rows := [960, 944, 1008, 2032, 896, 896, 0, 0, 0, 0, 944, 2032]
private def model04Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial093.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial093.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial093.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path15Model04

namespace Path16Model04
def model04Rows : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1792]
private def model04Core : Rows := [960, 4064, 2976, 3040, 4064, 896, 0, 0, 0, 0, 2976, 896]
private def model04Steps : List (Fin 13 × Fin 13) := [(5,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial093.rows, false, [0, 2, 3, 1, 5, 11, 6, 7, 8, 9, 10, 4]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial093.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial093.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path16Model04

namespace Path17Model09
def model09Rows : Rows := [1408, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 640, 3969]
private def model09Core : Rows := [1008, 1008, 1008, 2032, 768, 896, 0, 0, 0, 0, 320, 1984]
private def model09Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model09Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path17Model09

namespace Path20Model01
def model01Rows : Rows := [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 384, 4032]
private def model01Core : Rows := [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 384, 4032]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial118.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial118.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial118.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path20Model01

namespace Path20Model03
def model03Rows : Rows := [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1152, 4032]
private def model03Core : Rows := [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1152, 4032]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial120.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial120.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial120.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path20Model03

namespace Path20Model04
def model04Rows : Rows := [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1280, 3872]
private def model04Core : Rows := [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1280, 3872]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial121.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial121.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial121.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path20Model04

namespace Path20Model05
def model05Rows : Rows := [7552, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4224, 0]
private def model05Core : Rows := [7552, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4224, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial122.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial122.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial122.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path20Model05

namespace Path20Model07
def model07Rows : Rows := [7552, 6112, 6112, 6112, 8160, 5632, 5888, 0, 0, 4096, 0, 4224, 0]
private def model07Core : Rows := [3968, 3040, 3040, 3040, 4064, 2560, 2816, 0, 0, 0, 2176, 0]
private def model07Steps : List (Fin 13 × Fin 13) := [(9,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path20Model07

namespace Path21Model02
def model02Rows : Rows := [1792, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 640, 3969]
private def model02Core : Rows := [1008, 1008, 1008, 2032, 768, 896, 0, 0, 0, 0, 320, 1984]
private def model02Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model02Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path21Model02

namespace Path22Model06
def model06Rows : Rows := [7936, 6112, 6112, 6112, 8160, 1536, 1792, 4096, 0, 0, 0, 4608, 0]
private def model06Core : Rows := [3968, 3040, 3040, 3040, 4064, 768, 896, 0, 0, 0, 2304, 0]
private def model06Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial109.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path22Model06

namespace Path27Model09
def model09Rows : Rows := [8064, 6112, 6128, 8176, 1920, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model09Core : Rows := [8064, 6112, 6128, 8176, 1920, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path27Model09

namespace Path27Model10
def model10Rows : Rows := [8064, 6112, 6128, 8176, 1920, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model10Core : Rows := [8064, 6112, 6128, 8176, 1920, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial164.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path27Model10

namespace Path31Model07
def model07Rows : Rows := [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model07Core : Rows := [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial186.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial186.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial186.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path31Model07

namespace Path31Model08
def model08Rows : Rows := [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model08Core : Rows := [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial186.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial186.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial186.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path31Model08

namespace Path31Model11
def model11Rows : Rows := [8064, 5984, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model11Core : Rows := [8064, 5984, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial188.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial188.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial188.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path31Model11

namespace Path32Model00
def model00Rows : Rows := [8064, 5984, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model00Core : Rows := [8064, 5984, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial188.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial188.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial188.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path32Model00

namespace Path41Model03
def model03Rows : Rows := [8128, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536]
private def model03Core : Rows := [8128, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial242.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial242.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial242.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path41Model03

namespace Path42Model04
def model04Rows : Rows := [4032, 2016, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 640, 4000]
private def model04Core : Rows := [4032, 2016, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 640, 4000]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial247.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial247.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial247.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path42Model04

def models : List DenialModel := (((((Path00Model11.models ++ Path04Model01.models) ++ (Path04Model02.models ++ Path04Model04.models)) ++ ((Path04Model05.models ++ Path05Model00.models) ++ (Path05Model01.models ++ Path05Model08.models))) ++ (((Path06Model08.models ++ Path07Model06.models) ++ (Path07Model09.models ++ Path11Model09.models)) ++ ((Path14Model04.models ++ Path14Model11.models) ++ (Path15Model04.models ++ Path16Model04.models)))) ++ ((((Path17Model09.models ++ Path20Model01.models) ++ (Path20Model03.models ++ Path20Model04.models)) ++ ((Path20Model05.models ++ Path20Model07.models) ++ (Path21Model02.models ++ Path22Model06.models))) ++ (((Path27Model09.models ++ Path27Model10.models) ++ (Path31Model07.models ++ Path31Model08.models)) ++ ((Path31Model11.models ++ Path32Model00.models) ++ (Path41Model03.models ++ Path42Model04.models)))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [1792, 1792, 1984, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 1792, 1984, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3970]), (13, [1792, 1792, 4032, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 1792, 4032, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3970]), (13, [1792, 7936, 6080, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 7936, 8128, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4068]), (13, [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4072]), (13, [1792, 8064, 6080, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4066]), (13, [1792, 1984, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4066]), (13, [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [1920, 1984, 1888, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4066]), (13, [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [1408, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 640, 3969]), (13, [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 384, 4032]), (13, [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1152, 4032]), (13, [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1280, 3872]), (13, [7552, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4224, 0]), (13, [7552, 6112, 6112, 6112, 8160, 5632, 5888, 0, 0, 4096, 0, 4224, 0]), (13, [1792, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 640, 3969]), (13, [7936, 6112, 6112, 6112, 8160, 1536, 1792, 4096, 0, 0, 0, 4608, 0]), (13, [8064, 6112, 6128, 8176, 1920, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8064, 6112, 6128, 8176, 1920, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (13, [8064, 5984, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8064, 5984, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [8128, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536]), (13, [4032, 2016, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 640, 4000])]

theorem count : models.length = 32 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch010

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
