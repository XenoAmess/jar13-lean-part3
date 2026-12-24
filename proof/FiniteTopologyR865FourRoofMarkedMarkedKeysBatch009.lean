module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial046
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial106
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial119
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial013
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial018
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial105
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial033
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial051
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial236
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial050
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial020

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch009
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path01Model02
def model02Rows : Rows := [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 4032]
private def model02Core : Rows := [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 4032]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial013.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial013.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial013.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path01Model02

namespace Path01Model07
def model07Rows : Rows := [3712, 1920, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 640, 4032]
private def model07Core : Rows := [3712, 1920, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 640, 4032]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial018.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial018.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial018.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path01Model07

namespace Path02Model01
def model01Rows : Rows := [7808, 1920, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model01Core : Rows := [7808, 1920, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial020.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial020.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial020.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path02Model01

namespace Path04Model07
def model07Rows : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model07Core : Rows := [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial033.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial033.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial033.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path04Model07

namespace Path06Model04
def model04Rows : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model04Core : Rows := [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial046.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial046.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial046.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path06Model04

namespace Path07Model04
def model04Rows : Rows := [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model04Core : Rows := [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial050.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial050.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial050.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path07Model04

namespace Path07Model05
def model05Rows : Rows := [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model05Core : Rows := [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial051.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial051.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial051.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path07Model05

namespace Path10Model04
def model04Rows : Rows := [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model04Core : Rows := [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path10Model04

namespace Path17Model05
def model05Rows : Rows := [8064, 8128, 5984, 6112, 6112, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model05Core : Rows := [8064, 8128, 5984, 6112, 6112, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial105.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial105.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial105.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path17Model05

namespace Path17Model06
def model06Rows : Rows := [8064, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model06Core : Rows := [8064, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial106.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial106.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial106.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path17Model06

namespace Path19Model03
def model03Rows : Rows := [1408, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model03Core : Rows := [1408, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path19Model03

namespace Path19Model06
def model06Rows : Rows := [1408, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model06Core : Rows := [1408, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.rows, false, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path19Model06

namespace Path19Model08
def model08Rows : Rows := [1408, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model08Core : Rows := [1408, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.rows, false, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path19Model08

namespace Path19Model09
def model09Rows : Rows := [1408, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model09Core : Rows := [1408, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.rows, false, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial115.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path19Model09

namespace Path20Model02
def model02Rows : Rows := [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1152, 3744]
private def model02Core : Rows := [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1152, 3744]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial119.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial119.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial119.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path20Model02

namespace Path30Model11
def model11Rows : Rows := [1920, 1888, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1968, 4082]
private def model11Core : Rows := [960, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 984, 2040]
private def model11Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path30Model11

namespace Path33Model02
def model02Rows : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model02Core : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path33Model02

namespace Path33Model03
def model03Rows : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model03Core : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path33Model03

namespace Path33Model04
def model04Rows : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model04Core : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path33Model04

namespace Path40Model09
def model09Rows : Rows := [1984, 1984, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model09Core : Rows := [1984, 1984, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial236.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial236.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial236.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path40Model09

namespace Path42Model03
def model03Rows : Rows := [4032, 2016, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 384, 4000]
private def model03Core : Rows := [4032, 2016, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 384, 4000]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path42Model03

def models : List DenialModel := ((((Path01Model02.models ++ Path01Model07.models) ++ (Path02Model01.models ++ (Path04Model07.models ++ Path06Model04.models))) ++ ((Path07Model04.models ++ Path07Model05.models) ++ (Path10Model04.models ++ (Path17Model05.models ++ Path17Model06.models)))) ++ (((Path19Model03.models ++ Path19Model06.models) ++ (Path19Model08.models ++ (Path19Model09.models ++ Path20Model02.models))) ++ ((Path30Model11.models ++ (Path33Model02.models ++ Path33Model03.models)) ++ (Path33Model04.models ++ (Path40Model09.models ++ Path42Model03.models)))))

def expected : List (Nat × Rows) := [(13, [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 4032]), (13, [3712, 1920, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 640, 4032]), (13, [7808, 1920, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1792, 1792, 8128, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1792, 1920, 8128, 5984, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [1792, 3968, 1984, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (13, [1920, 3968, 1984, 1888, 1888, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (13, [8064, 8128, 5984, 6112, 6112, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [8064, 8128, 5984, 6112, 8160, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [1408, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [3456, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1152, 3744]), (13, [1920, 1888, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1968, 4082]), (13, [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]), (13, [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]), (13, [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]), (13, [1984, 1984, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [4032, 2016, 2016, 2016, 2016, 1792, 1536, 0, 0, 0, 0, 384, 4000])]

theorem count : models.length = 21 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch009

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
