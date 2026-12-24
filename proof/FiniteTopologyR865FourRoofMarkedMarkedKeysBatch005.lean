module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial232
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial061
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial237
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial223
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial226
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial102
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial193
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial199
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial134
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial224
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial007
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial187
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial163
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial212

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch005
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path00Model07
def model07Rows : Rows := [1664, 1920, 4032, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 768, 3969]
private def model07Core : Rows := [960, 2016, 1008, 1008, 960, 896, 0, 0, 0, 0, 384, 1984]
private def model07Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model07Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial007.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial007.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial007.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path00Model07

namespace Path02Model03
def model03Rows : Rows := [7808, 6016, 8128, 6112, 6112, 6016, 5888, 0, 4096, 0, 0, 4608, 0]
private def model03Core : Rows := [3968, 2944, 4032, 3040, 3040, 2944, 2816, 0, 0, 0, 2304, 0]
private def model03Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial007.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial007.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial007.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path02Model03

namespace Path06Model10
def model10Rows : Rows := [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model10Core : Rows := [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path06Model10

namespace Path06Model11
def model11Rows : Rows := [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model11Core : Rows := [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path06Model11

namespace Path07Model00
def model00Rows : Rows := [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model00Core : Rows := [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial048.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path07Model00

namespace Path09Model05
def model05Rows : Rows := [6016, 6016, 8128, 5984, 8032, 5888, 1792, 4096, 0, 0, 0, 4352, 0]
private def model05Core : Rows := [2944, 2944, 4032, 3040, 4064, 2944, 896, 0, 0, 0, 2176, 0]
private def model05Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial061.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial061.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial061.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path09Model05

namespace Path17Model00
def model00Rows : Rows := [3968, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model00Core : Rows := [3968, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial102.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial102.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial102.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path17Model00

namespace Path17Model08
def model08Rows : Rows := [3456, 4064, 4064, 4064, 4064, 3584, 3840, 0, 2048, 2048, 0, 0]
private def model08Core : Rows := [896, 992, 992, 992, 992, 768, 768, 0, 0, 0]
private def model08Steps : List (Fin 12 × Fin 12) := [(8,11), (9,11)]
private def model08Labels : Fin 10 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7, 10, 11]
private def model08Route : Route :=
  ⟨10, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩

theorem model08Denies (order : StrictOrder 12 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path17Model08

namespace Path18Model00
def model00Rows : Rows := [1408, 4064, 4064, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3969]
private def model00Core : Rows := [496, 496, 496, 496, 384, 384, 0, 0, 0, 448]
private def model00Steps : List (Fin 13 × Fin 13) := [(0,12), (8,11), (11,9)]
private def model00Labels : Fin 10 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 9, 10, 12]
private def model00Route : Route :=
  ⟨10, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.rows, false, [9, 0, 1, 2, 3, 4, 5, 6, 7, 8]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path18Model00

namespace Path18Model11
def model11Rows : Rows := [1408, 8160, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model11Core : Rows := [448, 992, 992, 992, 992, 384, 0, 0, 0, 384]
private def model11Steps : List (Fin 13 × Fin 13) := [(5,12), (9,11), (11,8)]
private def model11Labels : Fin 10 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 10, 12]
private def model11Route : Route :=
  ⟨10, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.rows, false, [0, 1, 2, 3, 4, 5, 9, 6, 7, 8]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 10 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨10, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial108.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path18Model11

namespace Path23Model01
def model01Rows : Rows := [7936, 8032, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model01Core : Rows := [3968, 4064, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial134.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial134.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial134.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path23Model01

namespace Path27Model07
def model07Rows : Rows := [3968, 2016, 2032, 2032, 1920, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model07Core : Rows := [3968, 2016, 2032, 2032, 1920, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial163.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial163.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial163.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path27Model07

namespace Path27Model08
def model08Rows : Rows := [3968, 2016, 2032, 2032, 1920, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model08Core : Rows := [3968, 2016, 2032, 2032, 1920, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial163.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial163.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial163.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path27Model08

namespace Path31Model10
def model10Rows : Rows := [8064, 1888, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model10Core : Rows := [8064, 1888, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial187.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial187.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial187.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path31Model10

namespace Path32Model10
def model10Rows : Rows := [1920, 4064, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model10Core : Rows := [1920, 4064, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial193.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial193.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial193.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path32Model10

namespace Path34Model04
def model04Rows : Rows := [8064, 2016, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model04Core : Rows := [8064, 2016, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial199.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial199.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial199.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path34Model04

namespace Path36Model03
def model03Rows : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 1664, 3984]
private def model03Core : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 1664, 3984]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial212.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial212.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial212.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path36Model03

namespace Path36Model04
def model04Rows : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 1664, 4000]
private def model04Core : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 1664, 4000]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial212.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial212.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial212.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path36Model04

namespace Path38Model06
def model06Rows : Rows := [6032, 8080, 2016, 8160, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model06Core : Rows := [6032, 8080, 2016, 8160, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial223.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial223.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial223.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path38Model06

namespace Path38Model07
def model07Rows : Rows := [6032, 8080, 6112, 8160, 5888, 6016, 1920, 0, 0, 0, 0, 4224, 0]
private def model07Core : Rows := [6032, 8080, 6112, 8160, 5888, 6016, 1920, 0, 0, 0, 0, 4224, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial224.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial224.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial224.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path38Model07

namespace Path38Model08
def model08Rows : Rows := [6032, 8080, 6112, 8160, 5888, 1920, 6016, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [6032, 8080, 6112, 8160, 5888, 1920, 6016, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial224.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial224.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial224.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path38Model08

namespace Path38Model10
def model10Rows : Rows := [6032, 8080, 8160, 8160, 5888, 1920, 8064, 0, 0, 0, 0, 4224, 0]
private def model10Core : Rows := [6032, 8080, 8160, 8160, 5888, 1920, 8064, 0, 0, 0, 0, 4224, 0]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial226.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial226.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial226.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path38Model10

namespace Path39Model04
def model04Rows : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1888, 4080]
private def model04Core : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1888, 4080]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial232.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial232.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial232.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path39Model04

namespace Path39Model07
def model07Rows : Rows := [6032, 8160, 8160, 8176, 5248, 7936, 7936, 0, 0, 0, 0, 4352, 0]
private def model07Core : Rows := [6032, 8160, 8160, 8176, 5248, 7936, 7936, 0, 0, 0, 0, 4352, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial232.rows, true, [7, 9, 8, 10, 4, 5, 6, 0, 1, 2, 3, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial232.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial232.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path39Model07

namespace Path40Model10
def model10Rows : Rows := [1984, 4032, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 384, 4000]
private def model10Core : Rows := [1984, 4032, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 384, 4000]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial237.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial237.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial237.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path40Model10

def models : List DenialModel := ((((Path00Model07.models ++ (Path02Model03.models ++ Path06Model10.models)) ++ (Path06Model11.models ++ (Path07Model00.models ++ Path09Model05.models))) ++ ((Path17Model00.models ++ (Path17Model08.models ++ Path18Model00.models)) ++ (Path18Model11.models ++ (Path23Model01.models ++ Path27Model07.models)))) ++ (((Path27Model08.models ++ (Path31Model10.models ++ Path32Model10.models)) ++ (Path34Model04.models ++ (Path36Model03.models ++ Path36Model04.models))) ++ ((Path38Model06.models ++ (Path38Model07.models ++ Path38Model08.models)) ++ ((Path38Model10.models ++ Path39Model04.models) ++ (Path39Model07.models ++ Path40Model10.models)))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 4032, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 768, 3969]), (13, [7808, 6016, 8128, 6112, 6112, 6016, 5888, 0, 4096, 0, 0, 4608, 0]), (13, [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1792, 1920, 8128, 8032, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [6016, 6016, 8128, 5984, 8032, 5888, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [3968, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (12, [3456, 4064, 4064, 4064, 4064, 3584, 3840, 0, 2048, 2048, 0, 0]), (13, [1408, 4064, 4064, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3969]), (13, [1408, 8160, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [7936, 8032, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [3968, 2016, 2032, 2032, 1920, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [3968, 2016, 2032, 2032, 1920, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (13, [8064, 1888, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1920, 4064, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]), (13, [8064, 2016, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]), (13, [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 1664, 3984]), (13, [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 1664, 4000]), (13, [6032, 8080, 2016, 8160, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]), (13, [6032, 8080, 6112, 8160, 5888, 6016, 1920, 0, 0, 0, 0, 4224, 0]), (13, [6032, 8080, 6112, 8160, 5888, 1920, 6016, 0, 0, 0, 0, 4224, 0]), (13, [6032, 8080, 8160, 8160, 5888, 1920, 8064, 0, 0, 0, 0, 4224, 0]), (13, [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1888, 4080]), (13, [6032, 8160, 8160, 8176, 5248, 7936, 7936, 0, 0, 0, 0, 4352, 0]), (13, [1984, 4032, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 384, 4000])]

theorem count : models.length = 25 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch005

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
