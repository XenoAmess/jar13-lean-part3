module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial058
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial065
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial073
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial076
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial081
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial083
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial085
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial090
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial176
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial177
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial179
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial228
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial229
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234
public import FiniteTopologyR865ElevenRoofFourMarkedSourcePath13Model06
public import FiniteTopologyR865ElevenRoofFourMarkedSourcePath14Model00
public import FiniteTopologyR865ElevenRoofFourMarkedSourcePath38Model09

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch001
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path09Model00
def model00Rows : Rows := [3968, 3968, 4032, 3936, 3936, 1792, 3840, 2048, 0, 0, 0, 0]
private def model00Core : Rows := [960, 960, 1008, 1008, 448, 960, 0, 0, 0, 0]
private def model00Steps : List (Fin 12 × Fin 12) := [(7,11), (2,6)]
private def model00Labels : Fin 10 → Fin 12 := ![0, 1, 3, 4, 5, 6, 8, 9, 10, 11]
private def model00Route : Route :=
  ⟨10, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial058.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩

theorem model00Denies (order : StrictOrder 12 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial058.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial058.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path09Model00

namespace Path09Model11
def model11Rows : Rows := [6016, 6016, 8128, 5984, 8032, 5888, 1792, 4096, 0, 0, 0, 5952, 0]
private def model11Core : Rows := [960, 960, 1008, 1008, 960, 448, 0, 0, 0, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(7,12), (2,11), (11,4)]
private def model11Labels : Fin 10 → Fin 13 := ![0, 1, 3, 4, 5, 6, 8, 9, 10, 12]
private def model11Route : Route :=
  ⟨10, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial058.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial058.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial058.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path09Model11

namespace Path10Model02
def model02Rows : Rows := [6016, 6016, 8128, 8032, 8032, 7936, 7936, 4096, 0, 0, 0, 4352, 0]
private def model02Core : Rows := [1472, 1472, 2032, 2032, 1984, 1984, 0, 0, 0, 1088, 0]
private def model02Steps : List (Fin 13 × Fin 13) := [(7,12), (2,6)]
private def model02Labels : Fin 11 → Fin 13 := ![0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨11, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial065.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial065.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial065.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path10Model02

namespace Path11Model03
def model03Rows : Rows := [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3458]
private def model03Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 1728]
private def model03Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path11Model03

namespace Path11Model05
def model05Rows : Rows := [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 896, 3970]
private def model05Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 448, 1984]
private def model05Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial073.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial073.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial073.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path11Model05

namespace Path11Model07
def model07Rows : Rows := [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1280, 3458]
private def model07Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 640, 1728]
private def model07Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path11Model07

namespace Path11Model08
def model08Rows : Rows := [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1792, 3970]
private def model08Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 896, 1984]
private def model08Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial076.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial076.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial076.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path11Model08

namespace Path11Model10
def model10Rows : Rows := [1792, 1152, 4064, 4064, 4064, 1792, 3840, 0, 0, 0, 0, 1280, 3458]
private def model10Core : Rows := [896, 2032, 2032, 2032, 896, 1920, 0, 0, 0, 0, 640, 1728]
private def model10Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path11Model10

namespace Path12Model01
def model01Rows : Rows := [5888, 7296, 6112, 6112, 8160, 5888, 5888, 0, 4096, 0, 0, 4224, 0]
private def model01Core : Rows := [2816, 3712, 3040, 3040, 4064, 2816, 2816, 0, 0, 0, 2176, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, false, [0, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 1]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path12Model01

namespace Path12Model02
def model02Rows : Rows := [5888, 7296, 6112, 6112, 8160, 5888, 5888, 0, 0, 4096, 0, 4224, 0]
private def model02Core : Rows := [2816, 3712, 3040, 3040, 4064, 2816, 2816, 0, 0, 0, 2176, 0]
private def model02Steps : List (Fin 13 × Fin 13) := [(9,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, false, [0, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 1]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path12Model02

namespace Path12Model03
def model03Rows : Rows := [5888, 7296, 6112, 6112, 8160, 5888, 5888, 0, 4096, 0, 0, 5120, 0]
private def model03Core : Rows := [2816, 3712, 3040, 3040, 4064, 2816, 2816, 0, 0, 0, 2560, 0]
private def model03Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.rows, false, [0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 1]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path12Model03

namespace Path12Model04
def model04Rows : Rows := [5888, 7296, 6112, 6112, 8160, 5888, 5888, 0, 0, 4096, 0, 5120, 0]
private def model04Core : Rows := [2816, 3712, 3040, 3040, 4064, 2816, 2816, 0, 0, 0, 2560, 0]
private def model04Steps : List (Fin 13 × Fin 13) := [(9,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.rows, false, [0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 1]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial075.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path12Model04

namespace Path12Model05
def model05Rows : Rows := [5888, 7296, 8160, 8160, 8160, 5888, 7936, 0, 4096, 0, 0, 5120, 0]
private def model05Core : Rows := [2816, 3712, 4064, 4064, 4064, 2816, 3840, 0, 0, 0, 2560, 0]
private def model05Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.rows, false, [0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 1]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path12Model05

namespace Path12Model06
def model06Rows : Rows := [5888, 7296, 8160, 8160, 8160, 5888, 7936, 0, 0, 4096, 0, 5120, 0]
private def model06Core : Rows := [2816, 3712, 4064, 4064, 4064, 2816, 3840, 0, 0, 0, 2560, 0]
private def model06Steps : List (Fin 13 × Fin 13) := [(9,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.rows, false, [0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 1]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial078.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path12Model06

namespace Path13Model01
def model01Rows : Rows := [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3970]
private def model01Core : Rows := [768, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model01Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial081.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial081.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial081.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path13Model01

namespace Path13Model02
def model02Rows : Rows := [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 640, 3713]
private def model02Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 320, 1856]
private def model02Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model02Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, false, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path13Model02

namespace Path13Model04
def model04Rows : Rows := [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 768, 3841]
private def model04Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 384, 1920]
private def model04Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model04Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial083.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial083.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial083.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path13Model04

namespace Path13Model05
def model05Rows : Rows := [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 896, 3969]
private def model05Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 448, 1984]
private def model05Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model05Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial073.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial073.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial073.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path13Model05

namespace Path13Model07
def model07Rows : Rows := [1536, 3840, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 768, 3841]
private def model07Core : Rows := [1920, 1008, 1008, 1008, 896, 896, 0, 0, 0, 0, 384, 1920]
private def model07Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model07Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial085.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial085.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial085.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path13Model07

namespace Path13Model08
def model08Rows : Rows := [1536, 7936, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model08Core : Rows := [768, 3968, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model08Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial081.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial081.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial081.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path13Model08

namespace Path13Model10
def model10Rows : Rows := [7680, 1792, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4608, 0]
private def model10Core : Rows := [3840, 896, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2304, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, false, [1, 2, 3, 4, 5, 6, 11, 8, 7, 9, 10, 0]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial071.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path13Model10

namespace Path13Model11
def model11Rows : Rows := [7680, 5888, 6112, 6112, 8160, 5888, 5888, 0, 4096, 0, 0, 4608, 0]
private def model11Core : Rows := [3840, 2816, 3040, 3040, 4064, 2816, 2816, 0, 0, 0, 2304, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial083.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial083.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial083.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path13Model11

namespace Path14Model01
def model01Rows : Rows := [7680, 7936, 6112, 6112, 6112, 5888, 5888, 0, 4096, 0, 0, 4608, 0]
private def model01Core : Rows := [3840, 3840, 3040, 3040, 3040, 2816, 2816, 0, 0, 0, 2304, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial085.rows, false, [0, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 1]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial085.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial085.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path14Model01

namespace Path14Model07
def model07Rows : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model07Core : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial090.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial090.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial090.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path14Model07

namespace Path29Model00
def model00Rows : Rows := [1792, 2016, 2032, 4080, 1536, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model00Core : Rows := [1008, 1016, 2040, 768, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model00Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model00Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path29Model00

namespace Path29Model04
def model04Rows : Rows := [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 640, 3728]
private def model04Core : Rows := [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 640, 3728]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial176.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial176.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial176.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path29Model04

namespace Path29Model05
def model05Rows : Rows := [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 640, 3969]
private def model05Core : Rows := [2032, 1016, 1016, 768, 896, 896, 0, 0, 0, 0, 320, 1984]
private def model05Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model05Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.rows, true, [7, 9, 8, 3, 4, 5, 11, 0, 1, 2, 10, 6]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path29Model05

namespace Path29Model06
def model06Rows : Rows := [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 768, 3856]
private def model06Core : Rows := [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 768, 3856]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial177.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial177.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial177.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path29Model06

namespace Path29Model08
def model08Rows : Rows := [1792, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [1792, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial179.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial179.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial179.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path29Model08

namespace Path29Model09
def model09Rows : Rows := [1792, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model09Core : Rows := [1792, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial177.rows, true, [7, 8, 9, 10, 4, 5, 6, 0, 1, 3, 2, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial177.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial177.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path29Model09

namespace Path30Model01
def model01Rows : Rows := [3840, 2016, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 768, 3856]
private def model01Core : Rows := [3840, 2016, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 768, 3856]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial179.rows, true, [7, 8, 10, 9, 4, 5, 6, 0, 1, 2, 3, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial179.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial179.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path30Model01

namespace Path30Model02
def model02Rows : Rows := [7936, 2016, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model02Core : Rows := [7936, 2016, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial176.rows, true, [7, 8, 9, 10, 4, 5, 6, 0, 1, 3, 2, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial176.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial176.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path30Model02

namespace Path30Model03
def model03Rows : Rows := [7936, 6112, 6128, 8176, 1536, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model03Core : Rows := [3968, 3040, 3056, 4080, 768, 896, 896, 0, 0, 0, 2176, 0]
private def model03Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path30Model03

namespace Path30Model06
def model06Rows : Rows := [7936, 8160, 6128, 6128, 1536, 1792, 1792, 4096, 0, 0, 0, 4608, 0]
private def model06Core : Rows := [3968, 4064, 3056, 3056, 768, 896, 896, 0, 0, 0, 2304, 0]
private def model06Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.rows, true, [7, 9, 8, 4, 5, 6, 0, 1, 2, 3, 10, 11]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial172.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path30Model06

namespace Path39Model00
def model00Rows : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 3472]
private def model00Core : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 3472]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial228.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial228.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial228.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path39Model00

namespace Path39Model01
def model01Rows : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 896, 3984]
private def model01Core : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 896, 3984]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial229.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial229.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial229.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path39Model01

namespace Path39Model10
def model10Rows : Rows := [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1152, 4000]
private def model10Core : Rows := [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1152, 4000]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path39Model10

namespace Path39Model11
def model11Rows : Rows := [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1152, 4032]
private def model11Core : Rows := [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1152, 4032]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path39Model11

namespace Path40Model00
def model00Rows : Rows := [8080, 6112, 6112, 8176, 1152, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model00Core : Rows := [8080, 6112, 6112, 8176, 1152, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.rows, true, [7, 8, 9, 10, 4, 5, 6, 0, 1, 2, 3, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path40Model00

namespace Path40Model01
def model01Rows : Rows := [8080, 6112, 6112, 8176, 1152, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model01Core : Rows := [8080, 6112, 6112, 8176, 1152, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.rows, true, [7, 8, 9, 10, 4, 6, 5, 0, 1, 2, 3, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial234.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path40Model01

namespace Path40Model04
def model04Rows : Rows := [8080, 2016, 8160, 6128, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model04Core : Rows := [8080, 2016, 8160, 6128, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial228.rows, true, [7, 9, 8, 10, 4, 5, 6, 0, 2, 1, 3, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial228.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial228.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path40Model04

namespace Path40Model05
def model05Rows : Rows := [8080, 8160, 8160, 6128, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model05Core : Rows := [8080, 8160, 8160, 6128, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial229.rows, true, [7, 9, 8, 10, 4, 5, 6, 0, 1, 2, 3, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial229.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial229.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path40Model05

def models : List DenialModel := (((((Path09Model00.models ++ Path09Model11.models) ++ (Path10Model02.models ++ (Path11Model03.models ++ Path11Model05.models))) ++ ((Path11Model07.models ++ (Path11Model08.models ++ Path11Model10.models)) ++ (Path12Model01.models ++ (Path12Model02.models ++ Path12Model03.models)))) ++ (((Path12Model04.models ++ Path12Model05.models) ++ (Path12Model06.models ++ (Path13Model01.models ++ Path13Model02.models))) ++ ((Path13Model04.models ++ (Path13Model05.models ++ FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path13Model06.models)) ++ (Path13Model07.models ++ (Path13Model08.models ++ Path13Model10.models))))) ++ ((((Path13Model11.models ++ FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path14Model00.models) ++ (Path14Model01.models ++ (Path14Model07.models ++ Path29Model00.models))) ++ ((Path29Model04.models ++ (Path29Model05.models ++ Path29Model06.models)) ++ (Path29Model08.models ++ (Path29Model09.models ++ Path30Model01.models)))) ++ (((Path30Model02.models ++ (Path30Model03.models ++ Path30Model06.models)) ++ (FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path38Model09.models ++ (Path39Model00.models ++ Path39Model01.models))) ++ ((Path39Model10.models ++ (Path39Model11.models ++ Path40Model00.models)) ++ (Path40Model01.models ++ (Path40Model04.models ++ Path40Model05.models))))))

def expected : List (Nat × Rows) := [(12, [3968, 3968, 4032, 3936, 3936, 1792, 3840, 2048, 0, 0, 0, 0]), (13, [6016, 6016, 8128, 5984, 8032, 5888, 1792, 4096, 0, 0, 0, 5952, 0]), (13, [6016, 6016, 8128, 8032, 8032, 7936, 7936, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3458]), (13, [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 896, 3970]), (13, [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1280, 3458]), (13, [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1792, 3970]), (13, [1792, 1152, 4064, 4064, 4064, 1792, 3840, 0, 0, 0, 0, 1280, 3458]), (13, [5888, 7296, 6112, 6112, 8160, 5888, 5888, 0, 4096, 0, 0, 4224, 0]), (13, [5888, 7296, 6112, 6112, 8160, 5888, 5888, 0, 0, 4096, 0, 4224, 0]), (13, [5888, 7296, 6112, 6112, 8160, 5888, 5888, 0, 4096, 0, 0, 5120, 0]), (13, [5888, 7296, 6112, 6112, 8160, 5888, 5888, 0, 0, 4096, 0, 5120, 0]), (13, [5888, 7296, 8160, 8160, 8160, 5888, 7936, 0, 4096, 0, 0, 5120, 0]), (13, [5888, 7296, 8160, 8160, 8160, 5888, 7936, 0, 0, 4096, 0, 5120, 0]), (13, [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3970]), (13, [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 640, 3713]), (13, [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 768, 3841]), (13, [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 896, 3969]), (13, [1536, 1792, 4064, 4064, 4064, 1792, 3840, 0, 0, 0, 0, 768, 3841]), (13, [1536, 3840, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 768, 3841]), (13, [1536, 7936, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7680, 1792, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4608, 0]), (13, [7680, 5888, 6112, 6112, 8160, 5888, 5888, 0, 4096, 0, 0, 4608, 0]), (13, [7680, 5888, 8160, 8160, 8160, 5888, 7936, 0, 4096, 0, 0, 4608, 0]), (13, [7680, 7936, 6112, 6112, 6112, 5888, 5888, 0, 4096, 0, 0, 4608, 0]), (13, [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1792, 2016, 2032, 4080, 1536, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 640, 3728]), (13, [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 640, 3969]), (13, [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 768, 3856]), (13, [1792, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1792, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]), (13, [3840, 2016, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 768, 3856]), (13, [7936, 2016, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]), (13, [7936, 6112, 6128, 8176, 1536, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 8160, 6128, 6128, 1536, 1792, 1792, 4096, 0, 0, 0, 4608, 0]), (13, [6032, 8080, 8160, 8160, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]), (13, [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 384, 3472]), (13, [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 896, 3984]), (13, [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1152, 4000]), (13, [3984, 2016, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1152, 4032]), (13, [8080, 6112, 6112, 8176, 1152, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8080, 6112, 6112, 8176, 1152, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [8080, 2016, 8160, 6128, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]), (13, [8080, 8160, 8160, 6128, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0])]

theorem count : models.length = 45 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch001

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
