module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial124
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial218
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial191
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial140
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial248
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial162
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial147
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial110
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch014
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path17Model10
def model10Rows : Rows := [1408, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 768, 3969]
private def model10Core : Rows := [1008, 1008, 1008, 2032, 768, 896, 0, 0, 0, 0, 384, 1984]
private def model10Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model10Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial110.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial110.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial110.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path17Model10

namespace Path20Model08
def model08Rows : Rows := [7552, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4352, 0]
private def model08Core : Rows := [7552, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4352, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial124.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial124.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial124.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path20Model08

namespace Path20Model09
def model09Rows : Rows := [7552, 6112, 6112, 6112, 8160, 5632, 5888, 0, 0, 4096, 0, 4352, 0]
private def model09Core : Rows := [3968, 3040, 3040, 3040, 4064, 2560, 2816, 0, 0, 0, 2304, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(9,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial110.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial110.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial110.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path20Model09

namespace Path23Model02
def model02Rows : Rows := [1920, 2016, 2032, 4080, 1920, 1920, 1920, 0, 0, 0, 0, 1968, 4082]
private def model02Core : Rows := [960, 1016, 2040, 960, 960, 960, 0, 0, 0, 0, 984, 2040]
private def model02Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model02Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨12, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path23Model02

namespace Path23Model03
def model03Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 384]
private def model03Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 384]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path23Model03

namespace Path23Model04
def model04Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 640]
private def model04Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 640]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path23Model04

namespace Path23Model05
def model05Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 768]
private def model05Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 768]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, false, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path23Model05

namespace Path23Model07
def model07Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1152]
private def model07Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1152]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path23Model07

namespace Path23Model08
def model08Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1280]
private def model08Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1280]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, false, [0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path23Model08

namespace Path23Model10
def model10Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1536]
private def model10Core : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1536]
private def model10Steps : List (Fin 13 × Fin 13) := []
private def model10Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨13, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, false, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11, 12]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path23Model10

namespace Path24Model01
def model01Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1920]
private def model01Core : Rows := [960, 4080, 3056, 4080, 960, 960, 0, 0, 0, 0, 3024, 960]
private def model01Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135.rows, false, [0, 2, 1, 4, 11, 5, 6, 7, 8, 9, 10, 3]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path24Model01

namespace Path24Model04
def model04Rows : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model04Core : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial140.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial140.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial140.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path24Model04

namespace Path24Model05
def model05Rows : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 768]
private def model05Core : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 768]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path24Model05

namespace Path24Model06
def model06Rows : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 1280]
private def model06Core : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 1280]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path24Model06

namespace Path24Model07
def model07Rows : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 1536]
private def model07Core : Rows := [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 1536]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path24Model07

namespace Path25Model03
def model03Rows : Rows := [1920, 2016, 8176, 8176, 3968, 1792, 1920, 0, 0, 0, 0, 384, 4000]
private def model03Core : Rows := [1920, 2016, 8176, 8176, 3968, 1792, 1920, 0, 0, 0, 0, 384, 4000]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial147.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial147.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial147.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path25Model03

namespace Path25Model04
def model04Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 768]
private def model04Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 768]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path25Model04

namespace Path25Model05
def model05Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1280]
private def model05Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1280]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path25Model05

namespace Path25Model06
def model06Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1536]
private def model06Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1536]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path25Model06

namespace Path25Model08
def model08Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 384]
private def model08Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 384]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path25Model08

namespace Path25Model09
def model09Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 640]
private def model09Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 640]
private def model09Steps : List (Fin 13 × Fin 13) := []
private def model09Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨13, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path25Model09

namespace Path26Model00
def model00Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1152]
private def model00Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1152]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path26Model00

namespace Path26Model07
def model07Rows : Rows := [1920, 4064, 8176, 8176, 1920, 1792, 3968, 0, 0, 0, 0, 384, 4000]
private def model07Core : Rows := [1920, 4064, 8176, 8176, 1920, 1792, 3968, 0, 0, 0, 0, 384, 4000]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path26Model07

namespace Path26Model08
def model08Rows : Rows := [1920, 8160, 8176, 8176, 1920, 1792, 3968, 0, 0, 0, 0, 384, 4000]
private def model08Core : Rows := [960, 4064, 4080, 4080, 960, 1984, 0, 0, 0, 0, 192, 1984]
private def model08Steps : List (Fin 13 × Fin 13) := [(5,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path26Model08

namespace Path26Model09
def model09Rows : Rows := [6016, 8160, 8176, 8176, 6016, 7936, 8064, 4096, 0, 0, 0, 4352, 0]
private def model09Core : Rows := [2944, 4064, 4080, 4080, 2944, 3968, 3968, 0, 0, 0, 2176, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156.rows, false, [0, 1, 2, 3, 4, 5, 7, 11, 8, 9, 10, 6]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path26Model09

namespace Path27Model06
def model06Rows : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1792]
private def model06Core : Rows := [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1792]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial162.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial162.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial162.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path27Model06

namespace Path31Model06
def model06Rows : Rows := [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model06Core : Rows := [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial185.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path31Model06

namespace Path32Model04
def model04Rows : Rows := [1920, 2016, 1904, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1840, 4082]
private def model04Core : Rows := [960, 952, 2040, 896, 896, 896, 0, 0, 0, 0, 920, 2040]
private def model04Steps : List (Fin 13 × Fin 13) := [(1,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial191.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial191.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial191.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path32Model04

namespace Path33Model05
def model05Rows : Rows := [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1792]
private def model05Core : Rows := [960, 4080, 2992, 4080, 896, 896, 0, 0, 0, 0, 2960, 896]
private def model05Steps : List (Fin 13 × Fin 13) := [(4,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial191.rows, false, [0, 2, 1, 4, 11, 5, 6, 7, 8, 9, 10, 3]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial191.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial191.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path33Model05

namespace Path37Model04
def model04Rows : Rows := [1664, 4080, 4080, 4080, 1792, 1792, 3840, 0, 0, 0, 0, 768, 3969]
private def model04Core : Rows := [2040, 2040, 2040, 896, 896, 1920, 0, 0, 0, 0, 384, 1984]
private def model04Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model04Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial218.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial218.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial218.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path37Model04

namespace Path38Model01
def model01Rows : Rows := [7808, 8176, 8176, 8176, 5888, 5888, 7936, 0, 4096, 0, 0, 4608, 0]
private def model01Core : Rows := [3968, 4080, 4080, 4080, 2816, 2816, 3840, 0, 0, 0, 2304, 0]
private def model01Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial218.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial218.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial218.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path38Model01

namespace Path42Model05
def model05Rows : Rows := [8128, 6112, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0]
private def model05Core : Rows := [8128, 6112, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial248.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial248.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial248.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path42Model05

def models : List DenialModel := (((((Path17Model10.models ++ Path20Model08.models) ++ (Path20Model09.models ++ Path23Model02.models)) ++ ((Path23Model03.models ++ Path23Model04.models) ++ (Path23Model05.models ++ Path23Model07.models))) ++ (((Path23Model08.models ++ Path23Model10.models) ++ (Path24Model01.models ++ Path24Model04.models)) ++ ((Path24Model05.models ++ Path24Model06.models) ++ (Path24Model07.models ++ Path25Model03.models)))) ++ ((((Path25Model04.models ++ Path25Model05.models) ++ (Path25Model06.models ++ Path25Model08.models)) ++ ((Path25Model09.models ++ Path26Model00.models) ++ (Path26Model07.models ++ Path26Model08.models))) ++ (((Path26Model09.models ++ Path27Model06.models) ++ (Path31Model06.models ++ Path32Model04.models)) ++ ((Path33Model05.models ++ Path37Model04.models) ++ (Path38Model01.models ++ Path42Model05.models)))))

def expected : List (Nat × Rows) := [(13, [1408, 2016, 2016, 2016, 4064, 1536, 1792, 0, 0, 0, 0, 768, 3969]), (13, [7552, 6112, 6112, 6112, 8160, 5632, 1792, 0, 0, 0, 0, 4352, 0]), (13, [7552, 6112, 6112, 6112, 8160, 5632, 5888, 0, 0, 4096, 0, 4352, 0]), (13, [1920, 2016, 2032, 4080, 1920, 1920, 1920, 0, 0, 0, 0, 1968, 4082]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 384]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 640]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 768]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1152]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1280]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1536]), (13, [1920, 8160, 6128, 8176, 6016, 1920, 1920, 0, 0, 0, 0, 6048, 1920]), (13, [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 4224, 0]), (13, [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 768]), (13, [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 1280]), (13, [1920, 8160, 6128, 8176, 5888, 1920, 1920, 0, 0, 0, 0, 6048, 1536]), (13, [1920, 2016, 8176, 8176, 3968, 1792, 1920, 0, 0, 0, 0, 384, 4000]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 768]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1280]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 5920, 1536]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 384]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 640]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1920, 0, 0, 0, 0, 6080, 1152]), (13, [1920, 4064, 8176, 8176, 1920, 1792, 3968, 0, 0, 0, 0, 384, 4000]), (13, [1920, 8160, 8176, 8176, 1920, 1792, 3968, 0, 0, 0, 0, 384, 4000]), (13, [6016, 8160, 8176, 8176, 6016, 7936, 8064, 4096, 0, 0, 0, 4352, 0]), (13, [1920, 8160, 6128, 8176, 6016, 1792, 1792, 0, 0, 0, 0, 5920, 1792]), (13, [3968, 1888, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 3984]), (13, [1920, 2016, 1904, 4080, 1792, 1792, 1792, 0, 0, 0, 0, 1840, 4082]), (13, [1920, 8160, 6000, 8176, 5888, 1792, 1792, 0, 0, 0, 0, 5920, 1792]), (13, [1664, 4080, 4080, 4080, 1792, 1792, 3840, 0, 0, 0, 0, 768, 3969]), (13, [7808, 8176, 8176, 8176, 5888, 5888, 7936, 0, 4096, 0, 0, 4608, 0]), (13, [8128, 6112, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 4224, 0])]

theorem count : models.length = 32 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch014

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
