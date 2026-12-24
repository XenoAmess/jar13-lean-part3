module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial003
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial053
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial128
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial116
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial249
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch013
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path00Model03
def model03Rows : Rows := [1664, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 384, 4032]
private def model03Core : Rows := [1664, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 384, 4032]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial003.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial003.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial003.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path00Model03

namespace Path07Model08
def model08Rows : Rows := [1792, 8064, 6080, 5984, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [1792, 8064, 6080, 5984, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial053.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial053.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial053.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path07Model08

namespace Path16Model06
def model06Rows : Rows := [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model06Core : Rows := [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 768]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path16Model06

namespace Path16Model07
def model07Rows : Rows := [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model07Core : Rows := [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1280]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path16Model07

namespace Path16Model08
def model08Rows : Rows := [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model08Core : Rows := [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1536]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial100.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path16Model08

namespace Path18Model01
def model01Rows : Rows := [1408, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model01Core : Rows := [1408, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path18Model01

namespace Path18Model02
def model02Rows : Rows := [1408, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model02Core : Rows := [1408, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, false, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path18Model02

namespace Path18Model03
def model03Rows : Rows := [1408, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model03Core : Rows := [1408, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, false, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path18Model03

namespace Path18Model04
def model04Rows : Rows := [1408, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model04Core : Rows := [1408, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path18Model04

namespace Path18Model05
def model05Rows : Rows := [1408, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model05Core : Rows := [1408, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, false, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path18Model05

namespace Path18Model06
def model06Rows : Rows := [1408, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model06Core : Rows := [1408, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, false, [0, 2, 4, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path18Model06

namespace Path18Model07
def model07Rows : Rows := [1408, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model07Core : Rows := [1408, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.rows, false, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path18Model07

namespace Path18Model08
def model08Rows : Rows := [1408, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model08Core : Rows := [1408, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, false, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial112.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path18Model08

namespace Path18Model09
def model09Rows : Rows := [1408, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model09Core : Rows := [1408, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.rows, false, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path18Model09

namespace Path18Model10
def model10Rows : Rows := [1408, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model10Core : Rows := [1408, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.rows, false, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial113.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path18Model10

namespace Path19Model10
def model10Rows : Rows := [1408, 8160, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model10Core : Rows := [704, 4064, 4064, 4064, 4064, 1920, 0, 0, 0, 0, 640, 1920]
private def model10Steps : List (Fin 13 × Fin 13) := [(5,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial116.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial116.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial116.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path19Model10

namespace Path20Model00
def model00Rows : Rows := [5504, 8160, 8160, 8160, 8160, 7680, 7936, 0, 4096, 0, 0, 5120, 0]
private def model00Core : Rows := [2688, 4064, 4064, 4064, 4064, 3840, 3840, 0, 0, 0, 2560, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial116.rows, false, [0, 1, 2, 3, 4, 5, 7, 9, 8, 11, 10, 6]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial116.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial116.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path20Model00

namespace Path21Model03
def model03Rows : Rows := [1792, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model03Core : Rows := [1792, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path21Model03

namespace Path21Model04
def model04Rows : Rows := [1792, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model04Core : Rows := [1792, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, false, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path21Model04

namespace Path21Model05
def model05Rows : Rows := [1792, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model05Core : Rows := [1792, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, false, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path21Model05

namespace Path21Model07
def model07Rows : Rows := [1792, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model07Core : Rows := [1792, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, false, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path21Model07

namespace Path21Model08
def model08Rows : Rows := [1792, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model08Core : Rows := [1792, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, false, [0, 2, 4, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path21Model08

namespace Path21Model10
def model10Rows : Rows := [1792, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model10Core : Rows := [1792, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, false, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path21Model10

namespace Path22Model01
def model01Rows : Rows := [1792, 8160, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]
private def model01Core : Rows := [896, 4064, 4064, 4064, 4064, 1920, 0, 0, 0, 0, 384, 1920]
private def model01Steps : List (Fin 13 × Fin 13) := [(5,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial128.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial128.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial128.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path22Model01

namespace Path22Model02
def model02Rows : Rows := [5888, 8160, 8160, 8160, 8160, 7680, 7936, 0, 4096, 0, 0, 4608, 0]
private def model02Core : Rows := [2816, 4064, 4064, 4064, 4064, 3840, 3840, 0, 0, 0, 2304, 0]
private def model02Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial128.rows, false, [0, 1, 2, 3, 4, 5, 7, 8, 11, 9, 10, 6]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial128.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial128.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path22Model02

namespace Path27Model01
def model01Rows : Rows := [1920, 2016, 8176, 8176, 3968, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model01Core : Rows := [1920, 2016, 8176, 8176, 3968, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path27Model01

namespace Path27Model02
def model02Rows : Rows := [1920, 2016, 8176, 8176, 3968, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model02Core : Rows := [1920, 2016, 8176, 8176, 3968, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path27Model02

namespace Path28Model06
def model06Rows : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model06Core : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path28Model06

namespace Path28Model07
def model07Rows : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model07Core : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path28Model07

namespace Path28Model08
def model08Rows : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model08Core : Rows := [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path28Model08

namespace Path31Model01
def model01Rows : Rows := [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model01Core : Rows := [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path31Model01

namespace Path31Model02
def model02Rows : Rows := [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model02Core : Rows := [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path31Model02

namespace Path31Model03
def model03Rows : Rows := [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model03Core : Rows := [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial184.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path31Model03

namespace Path33Model07
def model07Rows : Rows := [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model07Core : Rows := [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path33Model07

namespace Path33Model08
def model08Rows : Rows := [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model08Core : Rows := [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path33Model08

namespace Path33Model09
def model09Rows : Rows := [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model09Core : Rows := [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial196.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path33Model09

namespace Path37Model02
def model02Rows : Rows := [1664, 2032, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model02Core : Rows := [1016, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model02Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model02Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path37Model02

namespace Path37Model05
def model05Rows : Rows := [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 3984]
private def model05Core : Rows := [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 3984]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path37Model05

namespace Path37Model06
def model06Rows : Rows := [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 4000]
private def model06Core : Rows := [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 4000]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path37Model06

namespace Path37Model07
def model07Rows : Rows := [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 4032]
private def model07Core : Rows := [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 4032]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.rows, false, [0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial219.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path37Model07

namespace Path37Model11
def model11Rows : Rows := [7808, 6128, 6128, 8176, 5888, 5888, 5888, 0, 4096, 0, 0, 4224, 0]
private def model11Core : Rows := [3968, 3056, 3056, 4080, 2816, 2816, 2816, 0, 0, 0, 2176, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.rows, false, [1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 0]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path37Model11

namespace Path38Model02
def model02Rows : Rows := [1792, 2032, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model02Core : Rows := [1016, 1016, 2040, 896, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model02Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model02Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path38Model02

namespace Path38Model03
def model03Rows : Rows := [7936, 6128, 6128, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model03Core : Rows := [3968, 3056, 3056, 4080, 896, 896, 896, 0, 0, 0, 2176, 0]
private def model03Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial216.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path38Model03

namespace Path41Model07
def model07Rows : Rows := [1984, 8160, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model07Core : Rows := [1984, 8160, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path41Model07

namespace Path41Model10
def model10Rows : Rows := [1984, 8160, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model10Core : Rows := [1984, 8160, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.rows, false, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path41Model10

namespace Path42Model00
def model00Rows : Rows := [1984, 8160, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model00Core : Rows := [1984, 8160, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.rows, false, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path42Model00

namespace Path42Model01
def model01Rows : Rows := [1984, 4064, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model01Core : Rows := [1984, 4064, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.rows, false, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial244.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path42Model01

namespace Path42Model06
def model06Rows : Rows := [8128, 6112, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536]
private def model06Core : Rows := [8128, 6112, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial249.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial249.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial249.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path42Model06

def models : List DenialModel := (((((Path00Model03.models ++ (Path07Model08.models ++ Path16Model06.models)) ++ (Path16Model07.models ++ (Path16Model08.models ++ Path18Model01.models))) ++ ((Path18Model02.models ++ (Path18Model03.models ++ Path18Model04.models)) ++ (Path18Model05.models ++ (Path18Model06.models ++ Path18Model07.models)))) ++ (((Path18Model08.models ++ (Path18Model09.models ++ Path18Model10.models)) ++ (Path19Model10.models ++ (Path20Model00.models ++ Path21Model03.models))) ++ ((Path21Model04.models ++ (Path21Model05.models ++ Path21Model07.models)) ++ (Path21Model08.models ++ (Path21Model10.models ++ Path22Model01.models))))) ++ ((((Path22Model02.models ++ (Path27Model01.models ++ Path27Model02.models)) ++ (Path28Model06.models ++ (Path28Model07.models ++ Path28Model08.models))) ++ ((Path31Model01.models ++ (Path31Model02.models ++ Path31Model03.models)) ++ (Path33Model07.models ++ (Path33Model08.models ++ Path33Model09.models)))) ++ (((Path37Model02.models ++ (Path37Model05.models ++ Path37Model06.models)) ++ (Path37Model07.models ++ (Path37Model11.models ++ Path38Model02.models))) ++ ((Path38Model03.models ++ (Path41Model07.models ++ Path41Model10.models)) ++ (Path42Model00.models ++ (Path42Model01.models ++ Path42Model06.models))))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 1984, 8160, 8160, 3968, 1792, 0, 0, 0, 0, 384, 4032]), (13, [1792, 8064, 6080, 5984, 8160, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 768]), (13, [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1280]), (13, [1920, 8128, 8032, 6112, 6112, 5888, 1792, 0, 0, 0, 0, 5952, 1536]), (13, [1408, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 8160, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 8160, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 8160, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 4064, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1408, 8160, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [5504, 8160, 8160, 8160, 8160, 7680, 7936, 0, 4096, 0, 0, 5120, 0]), (13, [1792, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [1792, 8160, 8160, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 768, 3872]), (13, [5888, 8160, 8160, 8160, 8160, 7680, 7936, 0, 4096, 0, 0, 4608, 0]), (13, [1920, 2016, 8176, 8176, 3968, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [1920, 2016, 8176, 8176, 3968, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (13, [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]), (13, [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]), (13, [1792, 8160, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]), (13, [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]), (13, [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]), (13, [1920, 8032, 6128, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]), (13, [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 768]), (13, [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1280]), (13, [1920, 8160, 8048, 6128, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1536]), (13, [1664, 2032, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 3984]), (13, [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 4000]), (13, [3712, 2032, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 640, 4032]), (13, [7808, 6128, 6128, 8176, 5888, 5888, 5888, 0, 4096, 0, 0, 4224, 0]), (13, [1792, 2032, 2032, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7936, 6128, 6128, 8176, 1792, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1984, 8160, 8160, 8160, 4064, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 8160, 8160, 4064, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 8160, 4064, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [1984, 4064, 8160, 8160, 8160, 3840, 1536, 0, 0, 0, 0, 768, 3904]), (13, [8128, 6112, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536])]

theorem count : models.length = 48 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch013

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
