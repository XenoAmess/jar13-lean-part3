module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial052
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial019
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial167
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial096
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial017
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial139
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial103
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial023
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial032
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial021
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial241
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch011
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path01Model06
def model06Rows : Rows := [1664, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model06Core : Rows := [1664, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial017.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial017.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial017.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path01Model06

namespace Path01Model08
def model08Rows : Rows := [7808, 1920, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [7808, 1920, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial019.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial019.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial019.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path01Model08

namespace Path02Model07
def model07Rows : Rows := [7808, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model07Core : Rows := [7808, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial021.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial021.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial021.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path02Model07

namespace Path02Model11
def model11Rows : Rows := [1792, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 384, 4032]
private def model11Core : Rows := [1792, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 384, 4032]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial023.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial023.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial023.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path02Model11

namespace Path04Model06
def model06Rows : Rows := [1792, 1792, 4032, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model06Core : Rows := [1792, 1792, 4032, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial032.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial032.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial032.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path04Model06

namespace Path07Model07
def model07Rows : Rows := [1792, 8064, 1984, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model07Core : Rows := [1792, 8064, 1984, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial052.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial052.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial052.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path07Model07

namespace Path15Model10
def model10Rows : Rows := [1920, 4032, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model10Core : Rows := [1920, 4032, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial096.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial096.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial096.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path15Model10

namespace Path16Model01
def model01Rows : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model01Core : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path16Model01

namespace Path16Model02
def model02Rows : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model02Core : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path16Model02

namespace Path16Model03
def model03Rows : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model03Core : Rows := [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path16Model03

namespace Path17Model02
def model02Rows : Rows := [8064, 1984, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model02Core : Rows := [8064, 1984, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial103.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial103.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial103.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path17Model02

namespace Path21Model06
def model06Rows : Rows := [1792, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model06Core : Rows := [1792, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path21Model06

namespace Path21Model09
def model09Rows : Rows := [1792, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model09Core : Rows := [1792, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.rows, false, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path21Model09

namespace Path21Model11
def model11Rows : Rows := [1792, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model11Core : Rows := [1792, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.rows, false, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path21Model11

namespace Path22Model00
def model00Rows : Rows := [1792, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model00Core : Rows := [1792, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.rows, false, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial127.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path22Model00

namespace Path24Model03
def model03Rows : Rows := [1920, 4064, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]
private def model03Core : Rows := [1920, 4064, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial139.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial139.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial139.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path24Model03

namespace Path27Model03
def model03Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model03Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path27Model03

namespace Path27Model04
def model04Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model04Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path27Model04

namespace Path27Model05
def model05Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model05Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path27Model05

namespace Path28Model02
def model02Rows : Rows := [1792, 2016, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1840, 4082]
private def model02Core : Rows := [896, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 920, 2040]
private def model02Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial167.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial167.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial167.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path28Model02

namespace Path28Model09
def model09Rows : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1792]
private def model09Core : Rows := [896, 4080, 3056, 4080, 896, 896, 0, 0, 0, 0, 2960, 896]
private def model09Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial167.rows, false, [0, 2, 1, 4, 11, 5, 6, 7, 8, 9, 10, 3]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial167.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial167.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path28Model09

namespace Path36Model08
def model08Rows : Rows := [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model08Core : Rows := [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path36Model08

namespace Path36Model09
def model09Rows : Rows := [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model09Core : Rows := [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path36Model09

namespace Path36Model10
def model10Rows : Rows := [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model10Core : Rows := [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, false, [0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path36Model10

namespace Path36Model11
def model11Rows : Rows := [8064, 6128, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model11Core : Rows := [8064, 6128, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, true, [7, 8, 9, 10, 4, 5, 6, 0, 3, 1, 2, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path36Model11

namespace Path37Model00
def model00Rows : Rows := [8064, 6128, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model00Core : Rows := [8064, 6128, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, true, [7, 8, 9, 10, 5, 4, 6, 0, 3, 1, 2, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path37Model00

namespace Path37Model01
def model01Rows : Rows := [8064, 6128, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model01Core : Rows := [8064, 6128, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, true, [7, 8, 9, 10, 6, 4, 5, 0, 3, 1, 2, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial215.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path37Model01

namespace Path41Model02
def model02Rows : Rows := [8128, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0]
private def model02Core : Rows := [8128, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial241.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial241.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial241.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path41Model02

namespace Path41Model04
def model04Rows : Rows := [1984, 8160, 8160, 4064, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model04Core : Rows := [1984, 8160, 8160, 4064, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path41Model04

namespace Path41Model05
def model05Rows : Rows := [1984, 8160, 4064, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model05Core : Rows := [1984, 8160, 4064, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, false, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path41Model05

namespace Path41Model06
def model06Rows : Rows := [1984, 4064, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model06Core : Rows := [1984, 4064, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, false, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path41Model06

namespace Path41Model08
def model08Rows : Rows := [1984, 8160, 4064, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model08Core : Rows := [1984, 8160, 4064, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, false, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path41Model08

namespace Path41Model09
def model09Rows : Rows := [1984, 4064, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model09Core : Rows := [1984, 4064, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, false, [0, 2, 4, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path41Model09

namespace Path41Model11
def model11Rows : Rows := [1984, 4064, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model11Core : Rows := [1984, 4064, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model11Steps : List (Fin 13 × Fin 13) := []
private def model11Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨13, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, false, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial243.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path41Model11

def models : List DenialModel := (((((Path01Model06.models ++ Path01Model08.models) ++ (Path02Model07.models ++ Path02Model11.models)) ++ ((Path04Model06.models ++ Path07Model07.models) ++ (Path15Model10.models ++ Path16Model01.models))) ++ (((Path16Model02.models ++ Path16Model03.models) ++ (Path17Model02.models ++ Path21Model06.models)) ++ ((Path21Model09.models ++ Path21Model11.models) ++ (Path22Model00.models ++ (Path24Model03.models ++ Path27Model03.models))))) ++ ((((Path27Model04.models ++ Path27Model05.models) ++ (Path28Model02.models ++ Path28Model09.models)) ++ ((Path36Model08.models ++ Path36Model09.models) ++ (Path36Model10.models ++ Path36Model11.models))) ++ (((Path37Model00.models ++ Path37Model01.models) ++ (Path41Model02.models ++ Path41Model04.models)) ++ ((Path41Model05.models ++ Path41Model06.models) ++ (Path41Model08.models ++ (Path41Model09.models ++ Path41Model11.models))))))

def expected : List (Nat × Rows) := [(13, [1664, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]), (13, [7808, 1920, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]), (13, [7808, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1792, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 384, 4032]), (13, [1792, 1792, 4032, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [1792, 8064, 1984, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1920, 4032, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1920, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [8064, 1984, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1792, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1920, 4064, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0, 384, 3984]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 768]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1280]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1536]), (13, [1792, 2016, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1840, 4082]), (13, [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1792]), (13, [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]), (13, [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [3968, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (13, [8064, 6128, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8064, 6128, 6128, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8064, 6128, 6128, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [8128, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0]), (13, [1984, 8160, 8160, 4064, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 8160, 4064, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 4064, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 8160, 4064, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 4064, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 4064, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904])]

theorem count : models.length = 34 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch011

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
