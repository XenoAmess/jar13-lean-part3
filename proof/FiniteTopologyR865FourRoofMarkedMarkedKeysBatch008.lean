module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial098
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial211
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial111
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial025
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial201
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial068
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial066
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial059
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial132
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial197
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial227
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch008
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path03Model04
def model04Rows : Rows := [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1792]
private def model04Core : Rows := [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1792]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial025.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial025.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial025.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path03Model04

namespace Path04Model08
def model08Rows : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model08Core : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path04Model08

namespace Path04Model09
def model09Rows : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model09Core : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path04Model09

namespace Path04Model10
def model10Rows : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model10Core : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial034.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path04Model10

namespace Path05Model06
def model06Rows : Rows := [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model06Core : Rows := [960, 992, 944, 2032, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model06Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model06Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path05Model06

namespace Path06Model05
def model05Rows : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model05Core : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path06Model05

namespace Path06Model06
def model06Rows : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model06Core : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path06Model06

namespace Path06Model07
def model07Rows : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model07Core : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path06Model07

namespace Path07Model11
def model11Rows : Rows := [7936, 6016, 6080, 1888, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model11Core : Rows := [3968, 2944, 3008, 992, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path07Model11

namespace Path09Model01
def model01Rows : Rows := [1920, 1920, 4032, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model01Core : Rows := [1920, 1920, 4032, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial059.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial059.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial059.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path09Model01

namespace Path10Model03
def model03Rows : Rows := [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model03Core : Rows := [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial066.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial066.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial066.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path10Model03

namespace Path10Model05
def model05Rows : Rows := [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4072]
private def model05Core : Rows := [960, 1984, 992, 944, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model05Steps : List (Fin 13 × Fin 13) := [(3,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, false, [0, 2, 3, 11, 4, 5, 6, 7, 8, 9, 10, 1]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path10Model05

namespace Path10Model06
def model06Rows : Rows := [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4080]
private def model06Core : Rows := [960, 1984, 992, 944, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model06Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, false, [0, 2, 3, 11, 4, 5, 6, 7, 8, 9, 10, 1]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path10Model06

namespace Path10Model07
def model07Rows : Rows := [6016, 8064, 6080, 1888, 8032, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model07Core : Rows := [2944, 3968, 3008, 992, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model07Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial039.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path10Model07

namespace Path10Model11
def model11Rows : Rows := [1920, 8064, 8128, 5984, 5984, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model11Core : Rows := [1920, 8064, 8128, 5984, 5984, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial068.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial068.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial068.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path10Model11

namespace Path16Model00
def model00Rows : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model00Core : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial098.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial098.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial098.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path16Model00

namespace Path17Model11
def model11Rows : Rows := [1408, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 1536, 3969]
private def model11Core : Rows := [1008, 1008, 1008, 2032, 768, 896, 0, 0, 0, 0, 768, 1984]
private def model11Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model11Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial111.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial111.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial111.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path17Model11

namespace Path20Model10
def model10Rows : Rows := [7552, 6112, 6112, 6112, 8160, 5632, 5888, 0, 0, 4096, 0, 5120, 0]
private def model10Core : Rows := [3968, 3040, 3040, 3040, 4064, 2560, 2816, 0, 0, 0, 2560, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(9,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial111.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial111.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial111.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path20Model10

namespace Path22Model08
def model08Rows : Rows := [1792, 1888, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 4066]
private def model08Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model08Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial132.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial132.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial132.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path22Model08

namespace Path22Model10
def model10Rows : Rows := [1792, 8032, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model10Core : Rows := [896, 4064, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial132.rows, false, [0, 2, 3, 1, 5, 6, 11, 7, 8, 9, 10, 4]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial132.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial132.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path22Model10

namespace Path34Model00
def model00Rows : Rows := [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model00Core : Rows := [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial197.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial197.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial197.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path34Model00

namespace Path34Model08
def model08Rows : Rows := [8064, 8160, 6000, 6128, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [8064, 8160, 6000, 6128, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial201.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial201.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial201.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path34Model08

namespace Path34Model09
def model09Rows : Rows := [8064, 8160, 6000, 6128, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model09Core : Rows := [8064, 8160, 6000, 6128, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial201.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial201.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial201.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path34Model09

namespace Path36Model02
def model02Rows : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 896, 4032]
private def model02Core : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 896, 4032]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial211.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial211.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial211.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path36Model02

namespace Path38Model05
def model05Rows : Rows := [1936, 1936, 4064, 4064, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model05Core : Rows := [1936, 1936, 4064, 4064, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial222.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path38Model05

namespace Path38Model11
def model11Rows : Rows := [6032, 8080, 8160, 8160, 5888, 8064, 8064, 0, 0, 0, 0, 4224, 0]
private def model11Core : Rows := [6032, 8080, 8160, 8160, 5888, 8064, 8064, 0, 0, 0, 0, 4224, 0]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial227.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial227.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial227.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path38Model11

namespace Path40Model06
def model06Rows : Rows := [1984, 1984, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model06Core : Rows := [1984, 1984, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path40Model06

namespace Path40Model07
def model07Rows : Rows := [1984, 1984, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model07Core : Rows := [1984, 1984, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.rows, false, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path40Model07

namespace Path40Model08
def model08Rows : Rows := [1984, 1984, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model08Core : Rows := [1984, 1984, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.rows, false, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial235.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path40Model08

def models : List DenialModel := ((((Path03Model04.models ++ (Path04Model08.models ++ Path04Model09.models)) ++ ((Path04Model10.models ++ Path05Model06.models) ++ (Path06Model05.models ++ Path06Model06.models))) ++ ((Path06Model07.models ++ (Path07Model11.models ++ Path09Model01.models)) ++ ((Path10Model03.models ++ Path10Model05.models) ++ (Path10Model06.models ++ Path10Model07.models)))) ++ (((Path10Model11.models ++ (Path16Model00.models ++ Path17Model11.models)) ++ ((Path20Model10.models ++ Path22Model08.models) ++ (Path22Model10.models ++ Path34Model00.models))) ++ (((Path34Model08.models ++ Path34Model09.models) ++ (Path36Model02.models ++ Path38Model05.models)) ++ ((Path38Model11.models ++ Path40Model06.models) ++ (Path40Model07.models ++ Path40Model08.models)))))

def expected : List (Nat × Rows) := [(13, [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [7936, 6016, 6080, 1888, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 1920, 4032, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4072]), (13, [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4080]), (13, [6016, 8064, 6080, 1888, 8032, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 8064, 8128, 5984, 5984, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1408, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 1536, 3969]), (13, [7552, 6112, 6112, 6112, 8160, 5632, 5888, 0, 0, 4096, 0, 5120, 0]), (13, [1792, 1888, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 4066]), (13, [1792, 8032, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]), (13, [8064, 8160, 6000, 6128, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8064, 8160, 6000, 6128, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 896, 4032]), (13, [1936, 1936, 4064, 4064, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]), (13, [6032, 8080, 8160, 8160, 5888, 8064, 8064, 0, 0, 0, 0, 4224, 0]), (13, [1984, 1984, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 1984, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 1984, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904])]

theorem count : models.length = 29 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch008

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
