module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial217
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial245
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial143
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial157
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial205
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial206

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch015
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path23Model06
def model06Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 896]
private def model06Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 896]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path23Model06

namespace Path23Model09
def model09Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1408]
private def model09Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1408]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path23Model09

namespace Path23Model11
def model11Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1664]
private def model11Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1664]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path23Model11

namespace Path24Model00
def model00Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1792]
private def model00Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1792]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.rows, false, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path24Model00

namespace Path24Model02
def model02Rows : Rows := [1920, 2016, 2032, 4080, 1792, 1920, 1920, 0, 0, 0, 0, 1968, 4082]
private def model02Core : Rows := [960, 1016, 2040, 896, 960, 960, 0, 0, 0, 0, 984, 2040]
private def model02Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path24Model02

namespace Path24Model08
def model08Rows : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 1792]
private def model08Core : Rows := [960, 4080, 3056, 4080, 960, 960, 0, 0, 0, 0, 3024, 896]
private def model08Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138.rows, false, [0, 2, 1, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path24Model08

namespace Path24Model11
def model11Rows : Rows := [3968, 2016, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]
private def model11Core : Rows := [3968, 2016, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial143.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial143.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial143.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path24Model11

namespace Path25Model02
def model02Rows : Rows := [1920, 2016, 2032, 4080, 1920, 1792, 1920, 0, 0, 0, 0, 2000, 4082]
private def model02Core : Rows := [960, 1016, 2040, 960, 896, 960, 0, 0, 0, 0, 1000, 2040]
private def model02Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path25Model02

namespace Path25Model07
def model07Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1792]
private def model07Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1792]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path25Model07

namespace Path25Model10
def model10Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 768]
private def model10Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 768]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path25Model10

namespace Path25Model11
def model11Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 896]
private def model11Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 896]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path25Model11

namespace Path26Model01
def model01Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1280]
private def model01Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1280]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path26Model01

namespace Path26Model02
def model02Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1408]
private def model02Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1408]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path26Model02

namespace Path26Model03
def model03Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1536]
private def model03Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1536]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path26Model03

namespace Path26Model04
def model04Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1664]
private def model04Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1664]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path26Model04

namespace Path26Model05
def model05Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1792]
private def model05Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1792]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path26Model05

namespace Path26Model06
def model06Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1920]
private def model06Core : Rows := [960, 4080, 3056, 4080, 896, 960, 0, 0, 0, 0, 3040, 960]
private def model06Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146.rows, false, [0, 2, 1, 5, 4, 11, 6, 7, 8, 9, 10, 3]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path26Model06

namespace Path26Model10
def model10Rows : Rows := [3968, 2016, 2032, 2032, 1920, 1792, 1920, 0, 0, 0, 0, 384, 4000]
private def model10Core : Rows := [3968, 2016, 2032, 2032, 1920, 1792, 1920, 0, 0, 0, 0, 384, 4000]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial157.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial157.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial157.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path26Model10

namespace Path35Model02
def model02Rows : Rows := [1920, 8176, 8176, 4080, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model02Core : Rows := [1920, 8176, 8176, 4080, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path35Model02

namespace Path35Model03
def model03Rows : Rows := [1920, 8176, 4080, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model03Core : Rows := [1920, 8176, 4080, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.rows, false, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path35Model03

namespace Path35Model04
def model04Rows : Rows := [1920, 4080, 8176, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model04Core : Rows := [1920, 4080, 8176, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.rows, false, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path35Model04

namespace Path35Model05
def model05Rows : Rows := [1920, 8176, 8176, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model05Core : Rows := [960, 4080, 4080, 4080, 960, 1984, 0, 0, 0, 0, 192, 1984]
private def model05Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial205.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial205.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial205.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path35Model05

namespace Path35Model06
def model06Rows : Rows := [6016, 8176, 8176, 8176, 7936, 6016, 8064, 4096, 0, 0, 0, 4352, 0]
private def model06Core : Rows := [2944, 4080, 4080, 4080, 3968, 2944, 3968, 0, 0, 0, 2176, 0]
private def model06Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial205.rows, false, [0, 1, 2, 3, 5, 4, 7, 11, 8, 9, 10, 6]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial205.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial205.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path35Model06

namespace Path35Model07
def model07Rows : Rows := [3968, 2032, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]
private def model07Core : Rows := [3968, 2032, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial206.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial206.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial206.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path35Model07

namespace Path35Model08
def model08Rows : Rows := [8064, 6128, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [8064, 6128, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial207.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path35Model08

namespace Path37Model03
def model03Rows : Rows := [1664, 2032, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 768, 3969]
private def model03Core : Rows := [1016, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 384, 1984]
private def model03Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model03Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial217.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial217.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial217.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path37Model03

namespace Path37Model08
def model08Rows : Rows := [7808, 6128, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [7808, 6128, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path37Model08

namespace Path37Model09
def model09Rows : Rows := [7808, 6128, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model09Core : Rows := [7808, 6128, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path37Model09

namespace Path37Model10
def model10Rows : Rows := [7808, 6128, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model10Core : Rows := [7808, 6128, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.rows, false, [0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial220.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path37Model10

namespace Path38Model00
def model00Rows : Rows := [7808, 6128, 6128, 8176, 5888, 5888, 5888, 0, 4096, 0, 0, 4608, 0]
private def model00Core : Rows := [3968, 3056, 3056, 4080, 2816, 2816, 2816, 0, 0, 0, 2304, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial217.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial217.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial217.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path38Model00

namespace Path42Model02
def model02Rows : Rows := [1984, 8160, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model02Core : Rows := [1984, 8160, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial245.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial245.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial245.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path42Model02

def models : List DenialModel := ((((Path23Model06.models ++ (Path23Model09.models ++ Path23Model11.models)) ++ ((Path24Model00.models ++ Path24Model02.models) ++ (Path24Model08.models ++ Path24Model11.models))) ++ (((Path25Model02.models ++ Path25Model07.models) ++ (Path25Model10.models ++ Path25Model11.models)) ++ ((Path26Model01.models ++ Path26Model02.models) ++ (Path26Model03.models ++ Path26Model04.models)))) ++ ((((Path26Model05.models ++ Path26Model06.models) ++ (Path26Model10.models ++ Path35Model02.models)) ++ ((Path35Model03.models ++ Path35Model04.models) ++ (Path35Model05.models ++ Path35Model06.models))) ++ (((Path35Model07.models ++ Path35Model08.models) ++ (Path37Model03.models ++ Path37Model08.models)) ++ ((Path37Model09.models ++ Path37Model10.models) ++ (Path38Model00.models ++ Path42Model02.models)))))

def expected : List (Nat × Rows) := [(13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 896]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1408]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1664]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1792]), (13, [1920, 2016, 2032, 4080, 1792, 1920, 1920, 0, 0, 0, 0, 1968, 4082]), (13, [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 1792]), (13, [3968, 2016, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]), (13, [1920, 2016, 2032, 4080, 1920, 1792, 1920, 0, 0, 0, 0, 2000, 4082]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1792]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 768]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 896]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1280]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1408]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1536]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1664]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1792]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1920]), (13, [3968, 2016, 2032, 2032, 1920, 1792, 1920, 0, 0, 0, 0, 384, 4000]), (13, [1920, 8176, 8176, 4080, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]), (13, [1920, 8176, 4080, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]), (13, [1920, 4080, 8176, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]), (13, [1920, 8176, 8176, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]), (13, [6016, 8176, 8176, 8176, 7936, 6016, 8064, 4096, 0, 0, 0, 4352, 0]), (13, [3968, 2032, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]), (13, [8064, 6128, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]), (13, [1664, 2032, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 768, 3969]), (13, [7808, 6128, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]), (13, [7808, 6128, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [7808, 6128, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [7808, 6128, 6128, 8176, 5888, 5888, 5888, 0, 4096, 0, 0, 4608, 0]), (13, [1984, 8160, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904])]

theorem count : models.length = 31 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch015

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
