module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial123
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial004
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial088
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial125
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial130
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial089
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial044
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial030
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial097
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial144
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial054
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial022
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial165
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch012
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path00Model04
def model04Rows : Rows := [1664, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 640, 4032]
private def model04Core : Rows := [1664, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 640, 4032]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial004.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial004.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial004.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path00Model04

namespace Path02Model08
def model08Rows : Rows := [7808, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [7808, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial022.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial022.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial022.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path02Model08

namespace Path03Model07
def model07Rows : Rows := [1792, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model07Core : Rows := [1792, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial027.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path03Model07

namespace Path04Model03
def model03Rows : Rows := [1792, 1792, 1984, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4068]
private def model03Core : Rows := [896, 896, 1008, 2032, 896, 896, 0, 0, 0, 0, 944, 2032]
private def model03Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial030.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial030.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial030.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path04Model03

namespace Path04Model11
def model11Rows : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1792]
private def model11Core : Rows := [896, 896, 4064, 3040, 4064, 896, 0, 0, 0, 0, 2976, 896]
private def model11Steps : List (Fin 13 × Fin 13) := [(5,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial030.rows, false, [0, 1, 3, 2, 5, 11, 6, 7, 8, 9, 10, 4]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial030.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial030.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path04Model11

namespace Path06Model02
def model02Rows : Rows := [1792, 1920, 4032, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model02Core : Rows := [1792, 1920, 4032, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial044.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial044.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial044.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path06Model02

namespace Path07Model10
def model10Rows : Rows := [1792, 8064, 8128, 5984, 6112, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model10Core : Rows := [1792, 8064, 8128, 5984, 6112, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial054.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial054.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial054.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path07Model10

namespace Path14Model05
def model05Rows : Rows := [1792, 4032, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model05Core : Rows := [2016, 1008, 1008, 1008, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model05Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model05Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial088.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial088.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial088.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path14Model05

namespace Path14Model06
def model06Rows : Rows := [1792, 4032, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model06Core : Rows := [1792, 4032, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial089.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial089.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial089.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path14Model06

namespace Path14Model08
def model08Rows : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model08Core : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path14Model08

namespace Path14Model09
def model09Rows : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model09Core : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path14Model09

namespace Path14Model10
def model10Rows : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model10Core : Rows := [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path14Model10

namespace Path15Model01
def model01Rows : Rows := [7936, 8128, 6112, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model01Core : Rows := [3968, 4032, 3040, 3040, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial088.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial088.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial088.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path15Model01

namespace Path15Model11
def model11Rows : Rows := [1920, 4032, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4068]
private def model11Core : Rows := [960, 2016, 1008, 1008, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model11Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial097.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial097.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial097.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path15Model11

namespace Path16Model05
def model05Rows : Rows := [6016, 8128, 8032, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model05Core : Rows := [2944, 4032, 4064, 3040, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model05Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial097.rows, false, [0, 1, 3, 4, 5, 6, 11, 7, 8, 9, 10, 2]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial097.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial097.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path16Model05

namespace Path20Model06
def model06Rows : Rows := [7552, 6112, 6112, 6112, 8160, 1536, 5888, 0, 0, 0, 0, 4224, 0]
private def model06Core : Rows := [7552, 6112, 6112, 6112, 8160, 1536, 5888, 0, 0, 0, 0, 4224, 0]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial123.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial123.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial123.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path20Model06

namespace Path21Model01
def model01Rows : Rows := [1792, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 384, 3969]
private def model01Core : Rows := [1008, 1008, 1008, 2032, 768, 896, 0, 0, 0, 0, 192, 1984]
private def model01Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model01Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial125.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial125.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial125.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path21Model01

namespace Path22Model04
def model04Rows : Rows := [7936, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4352, 0]
private def model04Core : Rows := [7936, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4352, 0]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial130.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial130.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial130.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path22Model04

namespace Path22Model05
def model05Rows : Rows := [7936, 6112, 6112, 6112, 8160, 1536, 1792, 4096, 0, 0, 0, 4352, 0]
private def model05Core : Rows := [3968, 3040, 3040, 3040, 4064, 768, 896, 0, 0, 0, 2176, 0]
private def model05Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial125.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial125.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial125.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path22Model05

namespace Path24Model09
def model09Rows : Rows := [1920, 4064, 8176, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]
private def model09Core : Rows := [960, 2032, 4080, 4080, 960, 1984, 0, 0, 0, 0, 192, 1984]
private def model09Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path24Model09

namespace Path24Model10
def model10Rows : Rows := [6016, 8160, 8176, 8176, 7936, 6016, 8064, 4096, 0, 0, 0, 4352, 0]
private def model10Core : Rows := [2944, 4064, 4080, 4080, 3968, 2944, 3968, 0, 0, 0, 2176, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142.rows, false, [0, 1, 2, 3, 5, 6, 7, 11, 8, 9, 10, 4]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path24Model10

namespace Path25Model00
def model00Rows : Rows := [8064, 2016, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model00Core : Rows := [8064, 2016, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial144.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial144.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial144.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path25Model00

namespace Path27Model11
def model11Rows : Rows := [8064, 8160, 6128, 6128, 1920, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model11Core : Rows := [8064, 8160, 6128, 6128, 1920, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial165.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial165.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial165.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path27Model11

namespace Path28Model00
def model00Rows : Rows := [8064, 8160, 6128, 6128, 1920, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model00Core : Rows := [8064, 8160, 6128, 6128, 1920, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial165.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial165.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial165.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path28Model00

def models : List DenialModel := ((((Path00Model04.models ++ (Path02Model08.models ++ Path03Model07.models)) ++ (Path04Model03.models ++ (Path04Model11.models ++ Path06Model02.models))) ++ ((Path07Model10.models ++ (Path14Model05.models ++ Path14Model06.models)) ++ (Path14Model08.models ++ (Path14Model09.models ++ Path14Model10.models)))) ++ (((Path15Model01.models ++ (Path15Model11.models ++ Path16Model05.models)) ++ (Path20Model06.models ++ (Path21Model01.models ++ Path22Model04.models))) ++ ((Path22Model05.models ++ (Path24Model09.models ++ Path24Model10.models)) ++ (Path25Model00.models ++ (Path27Model11.models ++ Path28Model00.models)))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 640, 4032]), (13, [7808, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1792, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1792, 1792, 1984, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 1888, 4068]), (13, [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1792]), (13, [1792, 1920, 4032, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [1792, 8064, 8128, 5984, 6112, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1792, 4032, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 4032, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1792, 8128, 6112, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [7936, 8128, 6112, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 4032, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4068]), (13, [6016, 8128, 8032, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7552, 6112, 6112, 6112, 8160, 1536, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1792, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7936, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4352, 0]), (13, [7936, 6112, 6112, 6112, 8160, 1536, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 4064, 8176, 8176, 1792, 1920, 3968, 0, 0, 0, 0, 384, 3984]), (13, [6016, 8160, 8176, 8176, 7936, 6016, 8064, 4096, 0, 0, 0, 4352, 0]), (13, [8064, 2016, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]), (13, [8064, 8160, 6128, 6128, 1920, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8064, 8160, 6128, 6128, 1920, 1792, 5888, 0, 0, 0, 0, 4224, 0])]

theorem count : models.length = 24 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch012

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
