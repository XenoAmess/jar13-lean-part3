module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial170
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial070
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial209
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial173
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial011
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial190
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial238
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial192
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial036
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial189

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch003
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path01Model00
def model00Rows : Rows := [1664, 1920, 4032, 4064, 4064, 1920, 3840, 0, 0, 0, 0, 768, 3969]
private def model00Core : Rows := [960, 2016, 2032, 2032, 960, 1920, 0, 0, 0, 0, 384, 1984]
private def model00Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model00Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial011.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial011.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial011.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path01Model00

namespace Path02Model04
def model04Rows : Rows := [7808, 6016, 8128, 8160, 8160, 6016, 7936, 0, 4096, 0, 0, 4608, 0]
private def model04Core : Rows := [3968, 2944, 4032, 4064, 4064, 2944, 3840, 0, 0, 0, 2304, 0]
private def model04Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial011.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial011.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial011.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path02Model04

namespace Path05Model03
def model03Rows : Rows := [7936, 7936, 8128, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model03Core : Rows := [3968, 3968, 4032, 3040, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model03Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial036.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial036.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial036.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path05Model03

namespace Path05Model04
def model04Rows : Rows := [1792, 1920, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 2028]
private def model04Core : Rows := [448, 480, 504, 448, 448, 0, 0, 0, 0, 504]
private def model04Steps : List (Fin 12 × Fin 12) := [(2,11), (3,11)]
private def model04Labels : Fin 10 → Fin 12 := ![0, 1, 4, 5, 6, 7, 8, 9, 10, 11]
private def model04Route : Route :=
  ⟨10, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩

theorem model04Denies (order : StrictOrder 12 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path05Model04

namespace Path07Model01
def model01Rows : Rows := [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1792]
private def model01Core : Rows := [448, 480, 1008, 1008, 448, 0, 0, 0, 0, 448]
private def model01Steps : List (Fin 13 × Fin 13) := [(5,12), (3,11), (11,2)]
private def model01Labels : Fin 10 → Fin 13 := ![0, 1, 2, 4, 6, 7, 8, 9, 10, 12]
private def model01Route : Route :=
  ⟨10, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.rows, false, [0, 1, 2, 4, 9, 5, 6, 7, 8, 3]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path07Model01

namespace Path07Model02
def model02Rows : Rows := [1792, 6016, 8128, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 5952, 0]
private def model02Core : Rows := [448, 960, 1008, 1008, 448, 448, 0, 0, 0, 0]
private def model02Steps : List (Fin 13 × Fin 13) := [(7,12), (2,11), (11,3)]
private def model02Labels : Fin 10 → Fin 13 := ![0, 1, 3, 4, 5, 6, 8, 9, 10, 12]
private def model02Route : Route :=
  ⟨10, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.rows, false, [0, 1, 2, 4, 5, 9, 6, 7, 8, 3]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial037.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path07Model02

namespace Path08Model10
def model10Rows : Rows := [1920, 1920, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 2028]
private def model10Core : Rows := [480, 480, 472, 448, 448, 0, 0, 0, 0, 504]
private def model10Steps : List (Fin 12 × Fin 12) := [(2,11), (3,11)]
private def model10Labels : Fin 10 → Fin 12 := ![0, 1, 4, 5, 6, 7, 8, 9, 10, 11]
private def model10Route : Route :=
  ⟨10, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩

theorem model10Denies (order : StrictOrder 12 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path08Model10

namespace Path08Model11
def model11Rows : Rows := [1920, 1920, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 2036]
private def model11Core : Rows := [480, 480, 472, 448, 448, 0, 0, 0, 0, 504]
private def model11Steps : List (Fin 12 × Fin 12) := [(2,11), (4,11)]
private def model11Labels : Fin 10 → Fin 12 := ![0, 1, 3, 5, 6, 7, 8, 9, 10, 11]
private def model11Route : Route :=
  ⟨10, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩

theorem model11Denies (order : StrictOrder 12 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path08Model11

namespace Path09Model09
def model09Rows : Rows := [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 1792]
private def model09Core : Rows := [480, 480, 1008, 976, 448, 0, 0, 0, 0, 448]
private def model09Steps : List (Fin 13 × Fin 13) := [(5,12), (4,11), (11,2)]
private def model09Labels : Fin 10 → Fin 13 := ![0, 1, 2, 3, 6, 7, 8, 9, 10, 12]
private def model09Route : Route :=
  ⟨10, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.rows, false, [0, 1, 3, 4, 9, 5, 6, 7, 8, 2]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path09Model09

namespace Path09Model10
def model10Rows : Rows := [6016, 6016, 8128, 1888, 8032, 1792, 1792, 4096, 0, 0, 0, 5952, 0]
private def model10Core : Rows := [960, 960, 496, 1008, 448, 448, 0, 0, 0, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12), (2,11), (11,4)]
private def model10Labels : Fin 10 → Fin 13 := ![0, 1, 3, 4, 5, 6, 8, 9, 10, 12]
private def model10Route : Route :=
  ⟨10, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.rows, false, [0, 1, 2, 4, 5, 9, 6, 7, 8, 3]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial057.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path09Model10

namespace Path11Model00
def model00Rows : Rows := [1792, 1152, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 1923]
private def model00Core : Rows := [504, 504, 504, 448, 448, 0, 0, 0, 0, 480]
private def model00Steps : List (Fin 12 × Fin 12) := [(0,11), (1,11)]
private def model00Labels : Fin 10 → Fin 12 := ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def model00Route : Route :=
  ⟨10, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩

theorem model00Denies (order : StrictOrder 12 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path11Model00

namespace Path11Model01
def model01Rows : Rows := [1792, 1152, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 1954]
private def model01Core : Rows := [896, 1008, 1008, 1008, 896, 896, 0, 0, 0, 0, 976]
private def model01Steps : List (Fin 12 × Fin 12) := [(1,11)]
private def model01Labels : Fin 11 → Fin 12 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def model01Route : Route :=
  ⟨11, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial070.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

theorem model01Denies (order : StrictOrder 12 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial070.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial070.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path11Model01

namespace Path11Model02
def model02Rows : Rows := [1792, 1152, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 1986]
private def model02Core : Rows := [896, 1008, 1008, 1008, 896, 896, 0, 0, 0, 0, 992]
private def model02Steps : List (Fin 12 × Fin 12) := [(1,11)]
private def model02Labels : Fin 11 → Fin 12 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def model02Route : Route :=
  ⟨11, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial070.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]⟩

theorem model02Denies (order : StrictOrder 12 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial070.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial070.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path11Model02

namespace Path12Model10
def model10Rows : Rows := [7936, 7296, 6112, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 5120, 0]
private def model10Core : Rows := [960, 1008, 1008, 1008, 448, 448, 0, 0, 0, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12), (1,11), (11,0)]
private def model10Labels : Fin 10 → Fin 13 := ![0, 2, 3, 4, 5, 6, 8, 9, 10, 12]
private def model10Route : Route :=
  ⟨10, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, false, [1, 2, 3, 4, 5, 9, 6, 7, 8, 0]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path12Model10

namespace Path15Model02
def model02Rows : Rows := [1920, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 2022]
private def model02Core : Rows := [480, 504, 504, 448, 448, 0, 0, 0, 0, 504]
private def model02Steps : List (Fin 12 × Fin 12) := [(1,11), (2,11)]
private def model02Labels : Fin 10 → Fin 12 := ![0, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def model02Route : Route :=
  ⟨10, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, false, [1, 2, 9, 3, 4, 5, 6, 7, 8, 0]⟩

theorem model02Denies (order : StrictOrder 12 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path15Model02

namespace Path16Model09
def model09Rows : Rows := [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1792]
private def model09Core : Rows := [480, 1008, 1008, 1008, 448, 0, 0, 0, 0, 448]
private def model09Steps : List (Fin 13 × Fin 13) := [(5,12), (2,11), (11,1)]
private def model09Labels : Fin 10 → Fin 13 := ![0, 1, 3, 4, 6, 7, 8, 9, 10, 12]
private def model09Route : Route :=
  ⟨10, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, false, [1, 2, 3, 4, 9, 5, 6, 7, 8, 0]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path16Model09

namespace Path16Model10
def model10Rows : Rows := [6016, 8128, 8032, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 5952, 0]
private def model10Core : Rows := [960, 1008, 1008, 1008, 448, 448, 0, 0, 0, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12), (1,11), (11,2)]
private def model10Labels : Fin 10 → Fin 13 := ![0, 2, 3, 4, 5, 6, 8, 9, 10, 12]
private def model10Route : Route :=
  ⟨10, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, false, [1, 2, 3, 4, 5, 9, 6, 7, 8, 0]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial069.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path16Model10

namespace Path28Model05
def model05Rows : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model05Core : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial170.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial170.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial170.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path28Model05

namespace Path29Model01
def model01Rows : Rows := [1792, 2016, 2032, 4080, 1536, 1792, 1792, 0, 0, 0, 0, 640, 3969]
private def model01Core : Rows := [1008, 1016, 2040, 768, 896, 896, 0, 0, 0, 0, 320, 1984]
private def model01Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model01Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial173.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial173.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial173.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path29Model01

namespace Path29Model02
def model02Rows : Rows := [1792, 2016, 2032, 4080, 1536, 1792, 1792, 0, 0, 0, 0, 1840, 4082]
private def model02Core : Rows := [896, 1016, 2040, 768, 896, 896, 0, 0, 0, 0, 920, 2040]
private def model02Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path29Model02

namespace Path29Model10
def model10Rows : Rows := [1792, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model10Core : Rows := [896, 4080, 3056, 4080, 896, 896, 0, 0, 0, 0, 2960, 768]
private def model10Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.rows, false, [0, 2, 1, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path29Model10

namespace Path29Model11
def model11Rows : Rows := [1792, 4064, 8176, 8176, 1536, 1792, 3840, 0, 0, 0, 0, 768, 3856]
private def model11Core : Rows := [896, 2032, 4080, 4080, 896, 1920, 0, 0, 0, 0, 384, 1920]
private def model11Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.rows, true, [6, 9, 7, 11, 5, 4, 0, 1, 2, 3, 10, 8]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path29Model11

namespace Path30Model00
def model00Rows : Rows := [5888, 8160, 8176, 8176, 7680, 5888, 7936, 0, 4096, 0, 0, 4608, 0]
private def model00Core : Rows := [2816, 4064, 4080, 4080, 3840, 2816, 3840, 0, 0, 0, 2304, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.rows, true, [7, 9, 8, 4, 6, 5, 0, 1, 2, 3, 10, 11]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial174.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path30Model00

namespace Path30Model04
def model04Rows : Rows := [7936, 6112, 6128, 8176, 1536, 1792, 1792, 4096, 0, 0, 0, 4608, 0]
private def model04Core : Rows := [3968, 3040, 3056, 4080, 768, 896, 896, 0, 0, 0, 2304, 0]
private def model04Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial173.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial173.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial173.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path30Model04

namespace Path32Model02
def model02Rows : Rows := [3968, 4064, 3952, 4080, 3840, 1792, 1792, 2048, 0, 0, 0, 0]
private def model02Core : Rows := [1920, 2016, 2032, 2032, 1920, 896, 896, 0, 0, 0, 0]
private def model02Steps : List (Fin 12 × Fin 12) := [(7,11)]
private def model02Labels : Fin 11 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]
private def model02Route : Route :=
  ⟨11, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial189.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

theorem model02Denies (order : StrictOrder 12 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial189.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial189.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path32Model02

namespace Path32Model03
def model03Rows : Rows := [1920, 2016, 1904, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4084]
private def model03Core : Rows := [960, 1008, 2040, 896, 896, 896, 0, 0, 0, 0, 192, 2040]
private def model03Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial190.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial190.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial190.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path32Model03

namespace Path32Model05
def model05Rows : Rows := [1920, 2016, 1904, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1936, 4084]
private def model05Core : Rows := [480, 504, 1016, 448, 448, 0, 0, 0, 0, 480, 1016]
private def model05Steps : List (Fin 13 × Fin 13) := [(2,12), (4,11)]
private def model05Labels : Fin 11 → Fin 13 := ![0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨11, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial189.rows, false, [0, 1, 2, 10, 9, 3, 4, 6, 7, 8, 5]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial189.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial189.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path32Model05

namespace Path32Model06
def model06Rows : Rows := [1920, 2016, 1904, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1952, 4084]
private def model06Core : Rows := [960, 1008, 2040, 896, 896, 896, 0, 0, 0, 0, 976, 2040]
private def model06Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial192.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial192.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial192.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path32Model06

namespace Path32Model08
def model08Rows : Rows := [6016, 6112, 8048, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model08Core : Rows := [2944, 3040, 4080, 4080, 896, 896, 896, 0, 0, 0, 2176, 0]
private def model08Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial190.rows, false, [0, 1, 2, 4, 5, 6, 11, 7, 8, 9, 10, 3]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial190.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial190.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path32Model08

namespace Path32Model09
def model09Rows : Rows := [6016, 6112, 8048, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 5920, 0]
private def model09Core : Rows := [2944, 3040, 4080, 4080, 896, 896, 896, 0, 0, 0, 2976, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial192.rows, false, [0, 1, 2, 4, 5, 6, 11, 7, 8, 9, 10, 3]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial192.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial192.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path32Model09

namespace Path35Model11
def model11Rows : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 3776]
private def model11Core : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 3776]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial209.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial209.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial209.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path35Model11

namespace Path36Model00
def model00Rows : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 4048]
private def model00Core : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 4048]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path36Model00

namespace Path36Model01
def model01Rows : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 4064]
private def model01Core : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 4064]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial210.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path36Model01

namespace Path39Model08
def model08Rows : Rows := [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model08Core : Rows := [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path39Model08

namespace Path39Model09
def model09Rows : Rows := [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model09Core : Rows := [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path39Model09

namespace Path40Model02
def model02Rows : Rows := [8080, 6112, 8160, 6128, 1152, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model02Core : Rows := [8080, 6112, 8160, 6128, 1152, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.rows, true, [7, 8, 9, 10, 4, 5, 6, 0, 2, 1, 3, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path40Model02

namespace Path40Model03
def model03Rows : Rows := [8080, 6112, 8160, 6128, 1152, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model03Core : Rows := [8080, 6112, 8160, 6128, 1152, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.rows, true, [7, 8, 9, 10, 4, 6, 5, 0, 2, 1, 3, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial233.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path40Model03

namespace Path40Model11
def model11Rows : Rows := [1984, 4032, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 640, 4000]
private def model11Core : Rows := [1984, 4032, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 640, 4000]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial238.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial238.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial238.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path40Model11

def models : List DenialModel := (((((Path01Model00.models ++ Path02Model04.models) ++ (Path05Model03.models ++ Path05Model04.models)) ++ ((Path07Model01.models ++ Path07Model02.models) ++ (Path08Model10.models ++ (Path08Model11.models ++ Path09Model09.models)))) ++ (((Path09Model10.models ++ Path11Model00.models) ++ (Path11Model01.models ++ (Path11Model02.models ++ Path12Model10.models))) ++ ((Path15Model02.models ++ Path16Model09.models) ++ (Path16Model10.models ++ (Path28Model05.models ++ Path29Model01.models))))) ++ ((((Path29Model02.models ++ Path29Model10.models) ++ (Path29Model11.models ++ Path30Model00.models)) ++ ((Path30Model04.models ++ Path32Model02.models) ++ (Path32Model03.models ++ (Path32Model05.models ++ Path32Model06.models)))) ++ (((Path32Model08.models ++ Path32Model09.models) ++ (Path35Model11.models ++ (Path36Model00.models ++ Path36Model01.models))) ++ ((Path39Model08.models ++ Path39Model09.models) ++ (Path40Model02.models ++ (Path40Model03.models ++ Path40Model11.models))))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 4032, 4064, 4064, 1920, 3840, 0, 0, 0, 0, 768, 3969]), (13, [7808, 6016, 8128, 8160, 8160, 6016, 7936, 0, 4096, 0, 0, 4608, 0]), (13, [7936, 7936, 8128, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (12, [1792, 1920, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 2028]), (13, [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [1792, 6016, 8128, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 5952, 0]), (12, [1920, 1920, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 2028]), (12, [1920, 1920, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 2036]), (13, [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [6016, 6016, 8128, 1888, 8032, 1792, 1792, 4096, 0, 0, 0, 5952, 0]), (12, [1792, 1152, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 1923]), (12, [1792, 1152, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 1954]), (12, [1792, 1152, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 1986]), (13, [7936, 7296, 6112, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 5120, 0]), (12, [1920, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 2022]), (13, [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [6016, 8128, 8032, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 5952, 0]), (13, [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1792, 2016, 2032, 4080, 1536, 1792, 1792, 0, 0, 0, 0, 640, 3969]), (13, [1792, 2016, 2032, 4080, 1536, 1792, 1792, 0, 0, 0, 0, 1840, 4082]), (13, [1792, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 5920, 1536]), (13, [1792, 4064, 8176, 8176, 1536, 1792, 3840, 0, 0, 0, 0, 768, 3856]), (13, [5888, 8160, 8176, 8176, 7680, 5888, 7936, 0, 4096, 0, 0, 4608, 0]), (13, [7936, 6112, 6128, 8176, 1536, 1792, 1792, 4096, 0, 0, 0, 4608, 0]), (12, [3968, 4064, 3952, 4080, 3840, 1792, 1792, 2048, 0, 0, 0, 0]), (13, [1920, 2016, 1904, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4084]), (13, [1920, 2016, 1904, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1936, 4084]), (13, [1920, 2016, 1904, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1952, 4084]), (13, [6016, 6112, 8048, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [6016, 6112, 8048, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 5920, 0]), (13, [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 3776]), (13, [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 4048]), (13, [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 4064]), (13, [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (13, [8080, 6112, 8160, 6128, 1152, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8080, 6112, 8160, 6128, 1152, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1984, 4032, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 640, 4000])]

theorem count : models.length = 38 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch003

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
