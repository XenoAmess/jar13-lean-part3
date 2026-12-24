module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial038
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial221
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial063
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial239
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial040
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial213
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial056
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial049
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial026
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial104
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial009
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial101

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch006
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path00Model00
def model00Rows : Rows := [1664, 1920, 1984, 2016, 4064, 1920, 1792, 0, 0, 0, 0, 384, 3969]
private def model00Core : Rows := [960, 992, 1008, 2032, 960, 896, 0, 0, 0, 0, 192, 1984]
private def model00Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model00Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path00Model00

namespace Path00Model10
def model10Rows : Rows := [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1536]
private def model10Core : Rows := [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1536]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial009.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial009.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial009.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path00Model10

namespace Path01Model09
def model09Rows : Rows := [7808, 6016, 6080, 6112, 8160, 6016, 5888, 0, 4096, 0, 0, 4224, 0]
private def model09Core : Rows := [3968, 2944, 3008, 3040, 4064, 2944, 2816, 0, 0, 0, 2176, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, false, [1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 0]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path01Model09

namespace Path02Model09
def model09Rows : Rows := [1792, 1920, 1984, 2016, 4064, 1920, 1792, 0, 0, 0, 0, 384, 3969]
private def model09Core : Rows := [960, 992, 1008, 2032, 960, 896, 0, 0, 0, 0, 192, 1984]
private def model09Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model09Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path02Model09

namespace Path03Model01
def model01Rows : Rows := [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 768]
private def model01Core : Rows := [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 768]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path03Model01

namespace Path03Model02
def model02Rows : Rows := [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1280]
private def model02Core : Rows := [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1280]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path03Model02

namespace Path03Model03
def model03Rows : Rows := [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1536]
private def model03Core : Rows := [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1536]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial024.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path03Model03

namespace Path03Model06
def model06Rows : Rows := [1792, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 4032]
private def model06Core : Rows := [1792, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 4032]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial026.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial026.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial026.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path03Model06

namespace Path03Model09
def model09Rows : Rows := [7936, 6016, 6080, 6112, 8160, 6016, 1792, 4096, 0, 0, 0, 4352, 0]
private def model09Core : Rows := [3968, 2944, 3008, 3040, 4064, 2944, 896, 0, 0, 0, 2176, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path03Model09

namespace Path05Model05
def model05Rows : Rows := [1792, 3968, 4032, 3936, 4064, 3840, 1792, 2048, 0, 0, 0, 0]
private def model05Core : Rows := [896, 1920, 1984, 2016, 2016, 1920, 896, 0, 0, 0, 0]
private def model05Steps : List (Fin 12 × Fin 12) := [(7,11)]
private def model05Labels : Fin 11 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]
private def model05Route : Route :=
  ⟨11, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial038.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

theorem model05Denies (order : StrictOrder 12 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial038.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial038.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path05Model05

namespace Path05Model07
def model07Rows : Rows := [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 384, 4072]
private def model07Core : Rows := [896, 960, 992, 2032, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model07Steps : List (Fin 13 × Fin 13) := [(3,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial040.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial040.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial040.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path05Model07

namespace Path05Model09
def model09Rows : Rows := [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 1952, 4072]
private def model09Core : Rows := [448, 480, 496, 1008, 448, 0, 0, 0, 0, 480, 1008]
private def model09Steps : List (Fin 13 × Fin 13) := [(3,12), (5,11)]
private def model09Labels : Fin 11 → Fin 13 := ![0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨11, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial038.rows, false, [0, 1, 2, 3, 10, 9, 4, 6, 7, 8, 5]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial038.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial038.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path05Model09

namespace Path05Model11
def model11Rows : Rows := [1792, 6016, 6080, 8032, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model11Core : Rows := [896, 2944, 3008, 4064, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial040.rows, false, [0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial040.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial040.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path05Model11

namespace Path07Model03
def model03Rows : Rows := [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model03Core : Rows := [1984, 992, 944, 1008, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model03Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model03Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial049.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial049.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial049.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path07Model03

namespace Path08Model00
def model00Rows : Rows := [7936, 6016, 6080, 5984, 8160, 5888, 1792, 4096, 0, 0, 0, 4352, 0]
private def model00Core : Rows := [3968, 2944, 3008, 3040, 4064, 2944, 896, 0, 0, 0, 2176, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path08Model00

namespace Path08Model01
def model01Rows : Rows := [7936, 6016, 6080, 8032, 6112, 5888, 1792, 4096, 0, 0, 0, 4352, 0]
private def model01Core : Rows := [3968, 2944, 3008, 4064, 3040, 2944, 896, 0, 0, 0, 2176, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, false, [1, 2, 4, 3, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path08Model01

namespace Path08Model06
def model06Rows : Rows := [7936, 6016, 8128, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model06Core : Rows := [3968, 2944, 4032, 4064, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model06Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial056.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial056.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial056.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path08Model06

namespace Path08Model07
def model07Rows : Rows := [7936, 8064, 6080, 1888, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model07Core : Rows := [3968, 3968, 3008, 992, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model07Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial049.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial049.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial049.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path08Model07

namespace Path10Model00
def model00Rows : Rows := [6016, 6016, 8128, 8032, 8032, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model00Core : Rows := [2944, 2944, 4032, 4064, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial063.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial063.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial063.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path10Model00

namespace Path10Model08
def model08Rows : Rows := [6016, 8064, 6080, 5984, 8032, 5888, 1792, 4096, 0, 0, 0, 4352, 0]
private def model08Core : Rows := [2944, 3968, 3008, 3040, 4064, 2944, 896, 0, 0, 0, 2176, 0]
private def model08Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial000.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path10Model08

namespace Path16Model11
def model11Rows : Rows := [3968, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model11Core : Rows := [3968, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial101.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial101.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial101.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path16Model11

namespace Path17Model03
def model03Rows : Rows := [8064, 6080, 5984, 6112, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model03Core : Rows := [8064, 6080, 5984, 6112, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial104.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial104.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial104.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path17Model03

namespace Path30Model08
def model08Rows : Rows := [1920, 1888, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4066]
private def model08Core : Rows := [960, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model08Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path30Model08

namespace Path30Model09
def model09Rows : Rows := [1920, 1888, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1840, 3954]
private def model09Core : Rows := [960, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 920, 1976]
private def model09Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path30Model09

namespace Path31Model00
def model00Rows : Rows := [6016, 8032, 6128, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model00Core : Rows := [2944, 4064, 3056, 4080, 896, 896, 896, 0, 0, 0, 2176, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path31Model00

namespace Path31Model04
def model04Rows : Rows := [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1792]
private def model04Core : Rows := [960, 4016, 3056, 4080, 896, 896, 0, 0, 0, 0, 2960, 896]
private def model04Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.rows, false, [0, 2, 3, 4, 11, 5, 6, 7, 8, 9, 10, 1]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path31Model04

namespace Path32Model07
def model07Rows : Rows := [1920, 2016, 3952, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 1840, 4082]
private def model07Core : Rows := [960, 1976, 1016, 896, 896, 896, 0, 0, 0, 0, 920, 2040]
private def model07Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.rows, false, [0, 2, 11, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path32Model07

namespace Path32Model11
def model11Rows : Rows := [1920, 4064, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4084]
private def model11Core : Rows := [960, 2032, 1016, 896, 896, 896, 0, 0, 0, 0, 192, 2040]
private def model11Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.rows, false, [0, 2, 11, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path32Model11

namespace Path33Model06
def model06Rows : Rows := [6016, 8160, 8048, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model06Core : Rows := [2944, 4064, 4080, 3056, 896, 896, 896, 0, 0, 0, 2176, 0]
private def model06Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.rows, false, [0, 3, 2, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial180.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path33Model06

namespace Path33Model10
def model10Rows : Rows := [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1792]
private def model10Core : Rows := [960, 4080, 4016, 3056, 896, 896, 0, 0, 0, 0, 2960, 896]
private def model10Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.rows, false, [0, 3, 1, 4, 11, 5, 6, 7, 8, 9, 10, 2]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial181.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path33Model10

namespace Path36Model05
def model05Rows : Rows := [8064, 6128, 6128, 8176, 384, 384, 5632, 0, 0, 0, 0, 4224, 0]
private def model05Core : Rows := [8064, 6128, 6128, 8176, 384, 384, 5632, 0, 0, 0, 0, 4224, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial213.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial213.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial213.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path36Model05

namespace Path38Model04
def model04Rows : Rows := [1936, 1936, 2016, 4064, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]
private def model04Core : Rows := [1936, 1936, 2016, 4064, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial221.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial221.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial221.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path38Model04

namespace Path41Model00
def model00Rows : Rows := [1984, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0]
private def model00Core : Rows := [1984, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial239.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial239.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial239.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path41Model00

def models : List DenialModel := (((((Path00Model00.models ++ Path00Model10.models) ++ (Path01Model09.models ++ Path02Model09.models)) ++ ((Path03Model01.models ++ Path03Model02.models) ++ (Path03Model03.models ++ Path03Model06.models))) ++ (((Path03Model09.models ++ Path05Model05.models) ++ (Path05Model07.models ++ Path05Model09.models)) ++ ((Path05Model11.models ++ Path07Model03.models) ++ (Path08Model00.models ++ Path08Model01.models)))) ++ ((((Path08Model06.models ++ Path08Model07.models) ++ (Path10Model00.models ++ Path10Model08.models)) ++ ((Path16Model11.models ++ Path17Model03.models) ++ (Path30Model08.models ++ Path30Model09.models))) ++ (((Path31Model00.models ++ Path31Model04.models) ++ (Path32Model07.models ++ Path32Model11.models)) ++ ((Path33Model06.models ++ Path33Model10.models) ++ (Path36Model05.models ++ (Path38Model04.models ++ Path41Model00.models))))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 1984, 2016, 4064, 1920, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [7808, 6016, 6080, 6112, 8160, 6016, 5888, 0, 4096, 0, 0, 4224, 0]), (13, [1792, 1920, 1984, 2016, 4064, 1920, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1792, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [1792, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 4032]), (13, [7936, 6016, 6080, 6112, 8160, 6016, 1792, 4096, 0, 0, 0, 4352, 0]), (12, [1792, 3968, 4032, 3936, 4064, 3840, 1792, 2048, 0, 0, 0, 0]), (13, [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 384, 4072]), (13, [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 1952, 4072]), (13, [1792, 6016, 6080, 8032, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7936, 6016, 6080, 5984, 8160, 5888, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 6016, 6080, 8032, 6112, 5888, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 6016, 8128, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 8064, 6080, 1888, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [6016, 6016, 8128, 8032, 8032, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [6016, 8064, 6080, 5984, 8032, 5888, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [3968, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [8064, 6080, 5984, 6112, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1920, 1888, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4066]), (13, [1920, 1888, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1840, 3954]), (13, [6016, 8032, 6128, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1792]), (13, [1920, 2016, 3952, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 1840, 4082]), (13, [1920, 4064, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4084]), (13, [6016, 8160, 8048, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1792]), (13, [8064, 6128, 6128, 8176, 384, 384, 5632, 0, 0, 0, 0, 4224, 0]), (13, [1936, 1936, 2016, 4064, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]), (13, [1984, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0])]

theorem count : models.length = 33 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch006

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
