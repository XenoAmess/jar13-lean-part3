module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial005
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial015
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial194
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial064
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial035
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial208
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial133
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial129
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial008
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial055
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial086
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial092
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial169

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch004
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path00Model05
def model05Rows : Rows := [1664, 1920, 1984, 4064, 4064, 3968, 1792, 0, 0, 0, 0, 768, 3969]
private def model05Core : Rows := [960, 992, 2032, 2032, 1984, 896, 0, 0, 0, 0, 384, 1984]
private def model05Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model05Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial005.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial005.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial005.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path00Model05

namespace Path00Model06
def model06Rows : Rows := [1664, 1920, 4032, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 3969]
private def model06Core : Rows := [960, 2016, 1008, 1008, 960, 896, 0, 0, 0, 0, 192, 1984]
private def model06Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model06Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path00Model06

namespace Path00Model08
def model08Rows : Rows := [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 768]
private def model08Core : Rows := [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 768]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial008.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial008.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial008.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path00Model08

namespace Path00Model09
def model09Rows : Rows := [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1280]
private def model09Core : Rows := [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1280]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial008.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial008.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial008.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path00Model09

namespace Path01Model04
def model04Rows : Rows := [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 768, 3969]
private def model04Core : Rows := [1984, 992, 1008, 1008, 960, 896, 0, 0, 0, 0, 384, 1984]
private def model04Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model04Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial015.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial015.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial015.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path01Model04

namespace Path02Model00
def model00Rows : Rows := [7808, 6016, 6080, 8160, 8160, 8064, 5888, 0, 4096, 0, 0, 4608, 0]
private def model00Core : Rows := [3968, 2944, 3008, 4064, 4064, 3968, 2816, 0, 0, 0, 2304, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial005.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial005.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial005.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path02Model00

namespace Path02Model02
def model02Rows : Rows := [7808, 6016, 8128, 6112, 6112, 6016, 5888, 0, 4096, 0, 0, 4224, 0]
private def model02Core : Rows := [3968, 2944, 4032, 3040, 3040, 2944, 2816, 0, 0, 0, 2176, 0]
private def model02Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, false, [1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 0]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path02Model02

namespace Path02Model06
def model06Rows : Rows := [7808, 8064, 6080, 6112, 6112, 6016, 5888, 0, 4096, 0, 0, 4608, 0]
private def model06Core : Rows := [3968, 3968, 3008, 3040, 3040, 2944, 2816, 0, 0, 0, 2304, 0]
private def model06Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model06Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨12, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial015.rows, false, [0, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 1]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial015.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial015.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path02Model06

namespace Path03Model00
def model00Rows : Rows := [1792, 1920, 4032, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 3969]
private def model00Core : Rows := [960, 2016, 1008, 1008, 960, 896, 0, 0, 0, 0, 192, 1984]
private def model00Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model00Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path03Model00

namespace Path03Model11
def model11Rows : Rows := [7936, 6016, 8128, 6112, 6112, 6016, 1792, 4096, 0, 0, 0, 4352, 0]
private def model11Core : Rows := [3968, 2944, 4032, 3040, 3040, 2944, 896, 0, 0, 0, 2176, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path03Model11

namespace Path05Model02
def model02Rows : Rows := [7936, 7936, 6080, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model02Core : Rows := [3968, 3968, 3008, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model02Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial035.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial035.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial035.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path05Model02

namespace Path05Model10
def model10Rows : Rows := [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 1984, 4072]
private def model10Core : Rows := [896, 960, 992, 2032, 896, 896, 0, 0, 0, 0, 992, 2032]
private def model10Steps : List (Fin 13 × Fin 13) := [(3,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path05Model10

namespace Path06Model00
def model00Rows : Rows := [1792, 6016, 6080, 8032, 8160, 1792, 1792, 4096, 0, 0, 0, 5952, 0]
private def model00Core : Rows := [896, 2944, 3008, 4064, 4064, 896, 896, 0, 0, 0, 3008, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042.rows, false, [0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path06Model00

namespace Path08Model02
def model02Rows : Rows := [7936, 6016, 6080, 8032, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model02Core : Rows := [3968, 2944, 3008, 4064, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model02Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial055.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial055.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial055.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path08Model02

namespace Path08Model05
def model05Rows : Rows := [7936, 6016, 8128, 5984, 6112, 5888, 1792, 4096, 0, 0, 0, 4352, 0]
private def model05Core : Rows := [3968, 2944, 4032, 3040, 3040, 2944, 896, 0, 0, 0, 2176, 0]
private def model05Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial006.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path08Model05

namespace Path08Model09
def model09Rows : Rows := [7936, 8064, 6080, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model09Core : Rows := [3968, 3968, 3008, 4064, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial035.rows, false, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial035.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial035.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path08Model09

namespace Path09Model02
def model02Rows : Rows := [1920, 1920, 4032, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4072]
private def model02Core : Rows := [960, 960, 2016, 944, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model02Steps : List (Fin 13 × Fin 13) := [(3,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path09Model02

namespace Path09Model03
def model03Rows : Rows := [1920, 1920, 4032, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4080]
private def model03Core : Rows := [960, 960, 2016, 944, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model03Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path09Model03

namespace Path09Model04
def model04Rows : Rows := [6016, 6016, 8128, 1888, 8032, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model04Core : Rows := [2944, 2944, 4032, 992, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model04Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.rows, false, [0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial060.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path09Model04

namespace Path10Model01
def model01Rows : Rows := [6016, 6016, 8128, 8032, 8032, 7936, 1792, 4096, 0, 0, 0, 4352, 0]
private def model01Core : Rows := [2944, 2944, 4032, 4064, 4064, 3968, 896, 0, 0, 0, 2176, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial064.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial064.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial064.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path10Model01

namespace Path10Model09
def model09Rows : Rows := [6016, 8064, 6080, 8032, 8032, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model09Core : Rows := [2944, 3968, 3008, 4064, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial055.rows, false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial055.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial055.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path10Model09

namespace Path14Model02
def model02Rows : Rows := [7680, 7936, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4608, 0]
private def model02Core : Rows := [3840, 3968, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2304, 0]
private def model02Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial086.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial086.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial086.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path14Model02

namespace Path15Model03
def model03Rows : Rows := [1920, 1984, 1888, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 4068]
private def model03Core : Rows := [960, 992, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model03Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial092.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial092.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial092.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path15Model03

namespace Path15Model07
def model07Rows : Rows := [6016, 6080, 8032, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model07Core : Rows := [2944, 3008, 4064, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model07Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model07Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial092.rows, false, [0, 1, 3, 2, 5, 6, 11, 7, 8, 9, 10, 4]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial092.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial092.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path15Model07

namespace Path22Model03
def model03Rows : Rows := [3840, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 768, 3872]
private def model03Core : Rows := [3840, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 768, 3872]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial129.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial129.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial129.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path22Model03

namespace Path22Model09
def model09Rows : Rows := [1792, 1888, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1952, 4066]
private def model09Core : Rows := [896, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 976, 2032]
private def model09Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial133.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial133.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial133.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path22Model09

namespace Path22Model11
def model11Rows : Rows := [1792, 8032, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 5920, 0]
private def model11Core : Rows := [896, 4064, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2976, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial133.rows, false, [0, 2, 3, 1, 5, 6, 11, 7, 8, 9, 10, 4]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial133.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial133.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path22Model11

namespace Path28Model04
def model04Rows : Rows := [1792, 4064, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model04Core : Rows := [1792, 4064, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial169.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial169.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial169.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path28Model04

namespace Path33Model01
def model01Rows : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model01Core : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial194.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial194.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial194.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path33Model01

namespace Path35Model09
def model09Rows : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 2960]
private def model09Core : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 2960]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial208.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial208.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial208.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path35Model09

namespace Path35Model10
def model10Rows : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 2976]
private def model10Core : Rows := [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 2976]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial208.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial208.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial208.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path35Model10

def models : List DenialModel := ((((Path00Model05.models ++ (Path00Model06.models ++ Path00Model08.models)) ++ ((Path00Model09.models ++ Path01Model04.models) ++ (Path02Model00.models ++ Path02Model02.models))) ++ (((Path02Model06.models ++ Path03Model00.models) ++ (Path03Model11.models ++ Path05Model02.models)) ++ ((Path05Model10.models ++ Path06Model00.models) ++ (Path08Model02.models ++ Path08Model05.models)))) ++ ((((Path08Model09.models ++ Path09Model02.models) ++ (Path09Model03.models ++ Path09Model04.models)) ++ ((Path10Model01.models ++ Path10Model09.models) ++ (Path14Model02.models ++ Path15Model03.models))) ++ (((Path15Model07.models ++ Path22Model03.models) ++ (Path22Model09.models ++ Path22Model11.models)) ++ ((Path28Model04.models ++ Path33Model01.models) ++ (Path35Model09.models ++ Path35Model10.models)))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 1984, 4064, 4064, 3968, 1792, 0, 0, 0, 0, 768, 3969]), (13, [1664, 1920, 4032, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1664, 1920, 8128, 6112, 8160, 6016, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 768, 3969]), (13, [7808, 6016, 6080, 8160, 8160, 8064, 5888, 0, 4096, 0, 0, 4608, 0]), (13, [7808, 6016, 8128, 6112, 6112, 6016, 5888, 0, 4096, 0, 0, 4224, 0]), (13, [7808, 8064, 6080, 6112, 6112, 6016, 5888, 0, 4096, 0, 0, 4608, 0]), (13, [1792, 1920, 4032, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7936, 6016, 8128, 6112, 6112, 6016, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 7936, 6080, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 1920, 1984, 1888, 4064, 1792, 1792, 0, 0, 0, 0, 1984, 4072]), (13, [1792, 6016, 6080, 8032, 8160, 1792, 1792, 4096, 0, 0, 0, 5952, 0]), (13, [7936, 6016, 6080, 8032, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 6016, 8128, 5984, 6112, 5888, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 8064, 6080, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 1920, 4032, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4072]), (13, [1920, 1920, 4032, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4080]), (13, [6016, 6016, 8128, 1888, 8032, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [6016, 6016, 8128, 8032, 8032, 7936, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [6016, 8064, 6080, 8032, 8032, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7680, 7936, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4608, 0]), (13, [1920, 1984, 1888, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 4068]), (13, [6016, 6080, 8032, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [3840, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 768, 3872]), (13, [1792, 1888, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1952, 4066]), (13, [1792, 8032, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 5920, 0]), (13, [1792, 4064, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]), (13, [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]), (13, [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 2960]), (13, [3968, 2032, 2032, 2032, 384, 384, 1536, 0, 0, 0, 0, 640, 2976])]

theorem count : models.length = 31 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch004

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
