module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial072
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial082
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial231
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial079
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial230
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial095
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial094
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial178
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial175
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial074

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch002
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path00Model02
def model02Rows : Rows := [1664, 1920, 1984, 4064, 4064, 3968, 1792, 0, 0, 0, 0, 384, 3969]
private def model02Core : Rows := [960, 992, 2032, 2032, 1984, 896, 0, 0, 0, 0, 192, 1984]
private def model02Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model02Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path00Model02

namespace Path01Model11
def model11Rows : Rows := [7808, 6016, 6080, 8160, 8160, 8064, 5888, 0, 4096, 0, 0, 4224, 0]
private def model11Core : Rows := [3968, 2944, 3008, 4064, 4064, 3968, 2816, 0, 0, 0, 2176, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, false, [1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 0]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path01Model11

namespace Path02Model10
def model10Rows : Rows := [1792, 1920, 1984, 4064, 4064, 3968, 1792, 0, 0, 0, 0, 384, 3969]
private def model10Core : Rows := [960, 992, 2032, 2032, 1984, 896, 0, 0, 0, 0, 192, 1984]
private def model10Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model10Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path02Model10

namespace Path03Model10
def model10Rows : Rows := [7936, 6016, 6080, 8160, 8160, 8064, 1792, 4096, 0, 0, 0, 4352, 0]
private def model10Core : Rows := [3968, 2944, 3008, 4064, 4064, 3968, 896, 0, 0, 0, 2176, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path03Model10

namespace Path08Model03
def model03Rows : Rows := [7936, 6016, 6080, 8032, 8160, 7936, 1792, 4096, 0, 0, 0, 4352, 0]
private def model03Core : Rows := [3968, 2944, 3008, 4064, 4064, 3968, 896, 0, 0, 0, 2176, 0]
private def model03Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path08Model03

namespace Path09Model06
def model06Rows : Rows := [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model06Core : Rows := [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path09Model06

namespace Path09Model07
def model07Rows : Rows := [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model07Core : Rows := [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path09Model07

namespace Path09Model08
def model08Rows : Rows := [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model08Core : Rows := [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial062.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path09Model08

namespace Path10Model10
def model10Rows : Rows := [6016, 8064, 6080, 8032, 8032, 7936, 1792, 4096, 0, 0, 0, 4352, 0]
private def model10Core : Rows := [2944, 3968, 3008, 4064, 4064, 3968, 896, 0, 0, 0, 2176, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial002.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path10Model10

namespace Path11Model04
def model04Rows : Rows := [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model04Core : Rows := [576, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model04Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model04Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial072.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial072.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial072.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path11Model04

namespace Path11Model06
def model06Rows : Rows := [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1152, 3969]
private def model06Core : Rows := [576, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 576, 1984]
private def model06Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model06Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial074.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial074.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial074.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path11Model06

namespace Path11Model11
def model11Rows : Rows := [1792, 7296, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model11Core : Rows := [1792, 7296, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial079.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial079.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial079.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path11Model11

namespace Path12Model00
def model00Rows : Rows := [1792, 7296, 6112, 6112, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model00Core : Rows := [1792, 7296, 6112, 6112, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial079.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial079.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial079.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path12Model00

namespace Path12Model07
def model07Rows : Rows := [3840, 1152, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 1280, 3458]
private def model07Core : Rows := [1920, 1008, 1008, 1008, 896, 896, 0, 0, 0, 0, 640, 1728]
private def model07Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path12Model07

namespace Path12Model08
def model08Rows : Rows := [7936, 5248, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model08Core : Rows := [3968, 2560, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model08Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial072.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial072.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial072.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path12Model08

namespace Path12Model09
def model09Rows : Rows := [7936, 5248, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 5120, 0]
private def model09Core : Rows := [3968, 2560, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2560, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial074.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial074.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial074.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path12Model09

namespace Path12Model11
def model11Rows : Rows := [7936, 7296, 6112, 6112, 6112, 5888, 5888, 0, 4096, 0, 0, 5120, 0]
private def model11Core : Rows := [3840, 3712, 3040, 3040, 3040, 2816, 2816, 0, 0, 0, 2560, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.rows, false, [0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 1]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path12Model11

namespace Path13Model00
def model00Rows : Rows := [7936, 7296, 6112, 6112, 6112, 5888, 5888, 0, 0, 4096, 0, 5120, 0]
private def model00Core : Rows := [3840, 3712, 3040, 3040, 3040, 2816, 2816, 0, 0, 0, 2560, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(9,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.rows, false, [0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 1]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial080.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path13Model00

namespace Path13Model03
def model03Rows : Rows := [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 640, 3970]
private def model03Core : Rows := [768, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 320, 1984]
private def model03Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial082.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial082.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial082.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path13Model03

namespace Path13Model09
def model09Rows : Rows := [1536, 7936, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4608, 0]
private def model09Core : Rows := [768, 3968, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2304, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial082.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial082.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial082.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path13Model09

namespace Path15Model05
def model05Rows : Rows := [1920, 1984, 1888, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1952, 4068]
private def model05Core : Rows := [960, 992, 1008, 2032, 896, 896, 0, 0, 0, 0, 976, 2032]
private def model05Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial094.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial094.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial094.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path15Model05

namespace Path15Model06
def model06Rows : Rows := [1920, 1984, 1888, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1984, 4068]
private def model06Core : Rows := [960, 992, 1008, 2032, 896, 896, 0, 0, 0, 0, 992, 2032]
private def model06Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial095.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial095.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial095.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path15Model06

namespace Path15Model08
def model08Rows : Rows := [6016, 6080, 8032, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 5920, 0]
private def model08Core : Rows := [2944, 3008, 4064, 3040, 4064, 896, 896, 0, 0, 0, 2976, 0]
private def model08Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial094.rows, false, [0, 1, 3, 2, 5, 6, 11, 7, 8, 9, 10, 4]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial094.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial094.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path15Model08

namespace Path15Model09
def model09Rows : Rows := [6016, 6080, 8032, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 5952, 0]
private def model09Core : Rows := [2944, 3008, 4064, 3040, 4064, 896, 896, 0, 0, 0, 3008, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial095.rows, false, [0, 1, 3, 2, 5, 6, 11, 7, 8, 9, 10, 4]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial095.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial095.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path15Model09

namespace Path28Model01
def model01Rows : Rows := [1792, 2016, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model01Core : Rows := [1008, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model01Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model01Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path28Model01

namespace Path28Model03
def model03Rows : Rows := [1792, 4064, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model03Core : Rows := [2032, 1016, 1016, 896, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model03Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model03Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path28Model03

namespace Path28Model10
def model10Rows : Rows := [7936, 6112, 6128, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model10Core : Rows := [3968, 3040, 3056, 4080, 896, 896, 896, 0, 0, 0, 2176, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path28Model10

namespace Path28Model11
def model11Rows : Rows := [7936, 8160, 6128, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model11Core : Rows := [3968, 4064, 3056, 3056, 896, 896, 896, 0, 0, 0, 2176, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path28Model11

namespace Path29Model03
def model03Rows : Rows := [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model03Core : Rows := [2032, 1016, 1016, 768, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model03Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model03Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial175.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial175.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial175.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path29Model03

namespace Path29Model07
def model07Rows : Rows := [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 896, 3984]
private def model07Core : Rows := [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 896, 3984]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial178.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial178.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial178.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path29Model07

namespace Path30Model05
def model05Rows : Rows := [7936, 8160, 6128, 6128, 1536, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model05Core : Rows := [3968, 4064, 3056, 3056, 768, 896, 896, 0, 0, 0, 2176, 0]
private def model05Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial175.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial175.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial175.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path30Model05

namespace Path30Model07
def model07Rows : Rows := [7936, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model07Core : Rows := [7936, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial178.rows, true, [7, 8, 9, 10, 4, 5, 6, 0, 1, 3, 2, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial178.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial178.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path30Model07

namespace Path30Model10
def model10Rows : Rows := [1920, 1888, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1952, 4066]
private def model10Core : Rows := [960, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 976, 2032]
private def model10Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path30Model10

namespace Path31Model05
def model05Rows : Rows := [6016, 8032, 6128, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 5920, 0]
private def model05Core : Rows := [2944, 4064, 3056, 4080, 896, 896, 896, 0, 0, 0, 2976, 0]
private def model05Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path31Model05

namespace Path31Model09
def model09Rows : Rows := [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4066]
private def model09Core : Rows := [1984, 1016, 1016, 896, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model09Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.rows, false, [11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path31Model09

namespace Path32Model01
def model01Rows : Rows := [8064, 8032, 6128, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model01Core : Rows := [3968, 4064, 3056, 3056, 896, 896, 896, 0, 0, 0, 2176, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial168.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path32Model01

namespace Path33Model00
def model00Rows : Rows := [1920, 4064, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 1952, 4084]
private def model00Core : Rows := [960, 2032, 1016, 896, 896, 896, 0, 0, 0, 0, 976, 2040]
private def model00Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.rows, false, [0, 2, 11, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path33Model00

namespace Path33Model11
def model11Rows : Rows := [6016, 8160, 8048, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 5920, 0]
private def model11Core : Rows := [2944, 4064, 4080, 3056, 896, 896, 896, 0, 0, 0, 2976, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.rows, false, [0, 3, 2, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial182.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path33Model11

namespace Path34Model03
def model03Rows : Rows := [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4084]
private def model03Core : Rows := [1984, 1008, 1016, 896, 896, 896, 0, 0, 0, 0, 192, 2040]
private def model03Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.rows, false, [1, 2, 11, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path34Model03

namespace Path34Model07
def model07Rows : Rows := [8064, 6112, 8048, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model07Core : Rows := [3968, 3040, 4080, 3056, 896, 896, 896, 0, 0, 0, 2176, 0]
private def model07Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.rows, false, [1, 3, 2, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial166.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path34Model07

namespace Path39Model02
def model02Rows : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1280, 3472]
private def model02Core : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1280, 3472]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial230.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial230.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial230.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path39Model02

namespace Path39Model03
def model03Rows : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1792, 3984]
private def model03Core : Rows := [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1792, 3984]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial231.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial231.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial231.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path39Model03

namespace Path39Model05
def model05Rows : Rows := [6032, 2016, 8160, 8176, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model05Core : Rows := [6032, 2016, 8160, 8176, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial230.rows, true, [7, 9, 8, 10, 4, 5, 6, 0, 2, 1, 3, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial230.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial230.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path39Model05

namespace Path39Model06
def model06Rows : Rows := [6032, 8160, 8160, 8176, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model06Core : Rows := [6032, 8160, 8160, 8176, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial231.rows, true, [7, 9, 8, 10, 4, 5, 6, 0, 1, 2, 3, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial231.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial231.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path39Model06

def models : List DenialModel := (((((Path00Model02.models ++ Path01Model11.models) ++ (Path02Model10.models ++ (Path03Model10.models ++ Path08Model03.models))) ++ ((Path09Model06.models ++ (Path09Model07.models ++ Path09Model08.models)) ++ (Path10Model10.models ++ (Path11Model04.models ++ Path11Model06.models)))) ++ (((Path11Model11.models ++ Path12Model00.models) ++ (Path12Model07.models ++ (Path12Model08.models ++ Path12Model09.models))) ++ ((Path12Model11.models ++ (Path13Model00.models ++ Path13Model03.models)) ++ (Path13Model09.models ++ (Path15Model05.models ++ Path15Model06.models))))) ++ ((((Path15Model08.models ++ Path15Model09.models) ++ (Path28Model01.models ++ (Path28Model03.models ++ Path28Model10.models))) ++ ((Path28Model11.models ++ (Path29Model03.models ++ Path29Model07.models)) ++ (Path30Model05.models ++ (Path30Model07.models ++ Path30Model10.models)))) ++ (((Path31Model05.models ++ Path31Model09.models) ++ (Path32Model01.models ++ (Path33Model00.models ++ Path33Model11.models))) ++ ((Path34Model03.models ++ (Path34Model07.models ++ Path39Model02.models)) ++ (Path39Model03.models ++ (Path39Model05.models ++ Path39Model06.models))))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 1984, 4064, 4064, 3968, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7808, 6016, 6080, 8160, 8160, 8064, 5888, 0, 4096, 0, 0, 4224, 0]), (13, [1792, 1920, 1984, 4064, 4064, 3968, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7936, 6016, 6080, 8160, 8160, 8064, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 6016, 6080, 8032, 8160, 7936, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1920, 1920, 8128, 5984, 8032, 5888, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [6016, 8064, 6080, 8032, 8032, 7936, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 1152, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1152, 3969]), (13, [1792, 7296, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1792, 7296, 6112, 6112, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [3840, 1152, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 1280, 3458]), (13, [7936, 5248, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 5248, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 5120, 0]), (13, [7936, 7296, 6112, 6112, 6112, 5888, 5888, 0, 4096, 0, 0, 5120, 0]), (13, [7936, 7296, 6112, 6112, 6112, 5888, 5888, 0, 0, 4096, 0, 5120, 0]), (13, [1536, 1792, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 640, 3970]), (13, [1536, 7936, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4608, 0]), (13, [1920, 1984, 1888, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1952, 4068]), (13, [1920, 1984, 1888, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1984, 4068]), (13, [6016, 6080, 8032, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 5920, 0]), (13, [6016, 6080, 8032, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 5952, 0]), (13, [1792, 2016, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 4064, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7936, 6112, 6128, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 8160, 6128, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 4064, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0, 896, 3984]), (13, [7936, 8160, 6128, 6128, 1536, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 8160, 6128, 8176, 5632, 1792, 1792, 0, 0, 0, 0, 4352, 0]), (13, [1920, 1888, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1952, 4066]), (13, [6016, 8032, 6128, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 5920, 0]), (13, [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4066]), (13, [8064, 8032, 6128, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 4064, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 1952, 4084]), (13, [6016, 8160, 8048, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 5920, 0]), (13, [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4084]), (13, [8064, 6112, 8048, 6128, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1280, 3472]), (13, [1936, 2016, 4064, 2032, 1152, 1792, 1792, 0, 0, 0, 0, 1792, 3984]), (13, [6032, 2016, 8160, 8176, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0]), (13, [6032, 8160, 8160, 8176, 5248, 1792, 1792, 0, 0, 0, 0, 4352, 0])]

theorem count : models.length = 44 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch002

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
