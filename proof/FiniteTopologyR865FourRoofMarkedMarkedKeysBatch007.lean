module

public import FiniteTopologyLSThirteenCheckedSourceCoreMap
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial043
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial016
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial198
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial001
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial131
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial240
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial200
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial045
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial214
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial028
public import ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace MarkedKeysBatch007
open ThirteenFirstCoverSourceDenial
open ThirteenExceptionalTenCoreMarkCheck (DenialModel)
namespace Path00Model01
def model01Rows : Rows := [1664, 1920, 1984, 2016, 4064, 1920, 1792, 0, 0, 0, 0, 768, 3969]
private def model01Core : Rows := [960, 992, 1008, 2032, 960, 896, 0, 0, 0, 0, 384, 1984]
private def model01Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model01Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial001.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial001.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial001.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path00Model01

namespace Path01Model01
def model01Rows : Rows := [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 3969]
private def model01Core : Rows := [1984, 992, 1008, 1008, 960, 896, 0, 0, 0, 0, 192, 1984]
private def model01Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model01Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path01Model01

namespace Path01Model03
def model03Rows : Rows := [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 640, 4032]
private def model03Core : Rows := [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 640, 4032]
private def model03Steps : List (Fin 13 × Fin 13) := []
private def model03Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨13, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial014.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path01Model03

namespace Path01Model05
def model05Rows : Rows := [1664, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model05Core : Rows := [1664, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial016.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial016.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial016.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path01Model05

namespace Path01Model10
def model10Rows : Rows := [7808, 6016, 6080, 6112, 8160, 6016, 5888, 0, 4096, 0, 0, 4608, 0]
private def model10Core : Rows := [3968, 2944, 3008, 3040, 4064, 2944, 2816, 0, 0, 0, 2304, 0]
private def model10Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model10Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model10Route : Route :=
  ⟨12, model10Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial001.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 0]⟩

theorem model10Denies (order : StrictOrder 13 model10Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model10Core := orderCheck_sound (by decide +kernel)
  have stopped := model10Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial001.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial001.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model10Steps model10Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model10Rows, model10Denies⟩]
#print axioms model10Denies
end Path01Model10

namespace Path02Model05
def model05Rows : Rows := [7808, 8064, 6080, 6112, 6112, 6016, 5888, 0, 4096, 0, 0, 4224, 0]
private def model05Core : Rows := [3968, 3968, 3008, 3040, 3040, 2944, 2816, 0, 0, 0, 2176, 0]
private def model05Steps : List (Fin 13 × Fin 13) := [(8,12)]
private def model05Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, false, [0, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 1]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path02Model05

namespace Path03Model05
def model05Rows : Rows := [1792, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 3969]
private def model05Core : Rows := [1984, 992, 1008, 1008, 960, 896, 0, 0, 0, 0, 192, 1984]
private def model05Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model05Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨12, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path03Model05

namespace Path03Model08
def model08Rows : Rows := [1792, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model08Core : Rows := [1792, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]
private def model08Steps : List (Fin 13 × Fin 13) := []
private def model08Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨13, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial028.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial028.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial028.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path03Model08

namespace Path04Model00
def model00Rows : Rows := [7936, 8064, 6080, 6112, 6112, 6016, 1792, 4096, 0, 0, 0, 4352, 0]
private def model00Core : Rows := [3968, 3968, 3008, 3040, 3040, 2944, 896, 0, 0, 0, 2176, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path04Model00

namespace Path06Model01
def model01Rows : Rows := [1792, 1920, 4032, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model01Core : Rows := [960, 2016, 944, 1008, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model01Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model01Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial043.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial043.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial043.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path06Model01

namespace Path06Model03
def model03Rows : Rows := [1792, 1920, 4032, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4072]
private def model03Core : Rows := [896, 960, 2016, 1008, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model03Steps : List (Fin 13 × Fin 13) := [(3,12)]
private def model03Labels : Fin 12 → Fin 13 := ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial045.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial045.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial045.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path06Model03

namespace Path06Model09
def model09Rows : Rows := [1792, 6016, 8128, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model09Core : Rows := [896, 2944, 4032, 4064, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model09Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model09Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model09Route : Route :=
  ⟨12, model09Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial045.rows, false, [0, 1, 2, 4, 5, 6, 11, 7, 8, 9, 10, 3]⟩

theorem model09Denies (order : StrictOrder 13 model09Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model09Core := orderCheck_sound (by decide +kernel)
  have stopped := model09Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial045.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial045.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model09Steps model09Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model09Rows, model09Denies⟩]
#print axioms model09Denies
end Path06Model09

namespace Path08Model04
def model04Rows : Rows := [7936, 6016, 8128, 1888, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model04Core : Rows := [3968, 2944, 4032, 992, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model04Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial043.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial043.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial043.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path08Model04

namespace Path08Model08
def model08Rows : Rows := [7936, 8064, 6080, 5984, 6112, 5888, 1792, 4096, 0, 0, 0, 4352, 0]
private def model08Core : Rows := [3968, 3968, 3008, 3040, 3040, 2944, 896, 0, 0, 0, 2176, 0]
private def model08Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model08Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model08Route : Route :=
  ⟨12, model08Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, false, [0, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 1]⟩

theorem model08Denies (order : StrictOrder 13 model08Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model08Core := orderCheck_sound (by decide +kernel)
  have stopped := model08Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial012.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model08Steps model08Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model08Rows, model08Denies⟩]
#print axioms model08Denies
end Path08Model08

namespace Path14Model03
def model03Rows : Rows := [1792, 1984, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model03Core : Rows := [992, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model03Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model03Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model03Route : Route :=
  ⟨12, model03Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model03Denies (order : StrictOrder 13 model03Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model03Core := orderCheck_sound (by decide +kernel)
  have stopped := model03Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model03Steps model03Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model03Rows, model03Denies⟩]
#print axioms model03Denies
end Path14Model03

namespace Path15Model00
def model00Rows : Rows := [7936, 6080, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model00Core : Rows := [3968, 3008, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path15Model00

namespace Path17Model01
def model01Rows : Rows := [3968, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4068]
private def model01Core : Rows := [1984, 992, 1008, 1008, 896, 896, 0, 0, 0, 0, 192, 2032]
private def model01Steps : List (Fin 13 × Fin 13) := [(2,12)]
private def model01Labels : Fin 12 → Fin 13 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨12, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.rows, false, [1, 2, 3, 11, 4, 5, 6, 7, 8, 9, 10, 0]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path17Model01

namespace Path17Model04
def model04Rows : Rows := [8064, 6080, 8032, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model04Core : Rows := [3968, 3008, 4064, 3040, 3040, 896, 896, 0, 0, 0, 2176, 0]
private def model04Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model04Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨12, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.rows, false, [1, 3, 4, 2, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial087.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path17Model04

namespace Path17Model07
def model07Rows : Rows := [1408, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1953]
private def model07Core : Rows := [1008, 1008, 1008, 1008, 768, 896, 0, 0, 0, 0, 976]
private def model07Steps : List (Fin 12 × Fin 12) := [(0,11)]
private def model07Labels : Fin 11 → Fin 12 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def model07Route : Route :=
  ⟨11, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

theorem model07Denies (order : StrictOrder 12 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨12, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path17Model07

namespace Path19Model00
def model00Rows : Rows := [1408, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model00Core : Rows := [1408, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model00Steps : List (Fin 13 × Fin 13) := []
private def model00Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨13, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path19Model00

namespace Path19Model01
def model01Rows : Rows := [1408, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model01Core : Rows := [1408, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, false, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path19Model01

namespace Path19Model02
def model02Rows : Rows := [1408, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model02Core : Rows := [1408, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, false, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path19Model02

namespace Path19Model04
def model04Rows : Rows := [1408, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model04Core : Rows := [1408, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model04Steps : List (Fin 13 × Fin 13) := []
private def model04Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model04Route : Route :=
  ⟨13, model04Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, false, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model04Denies (order : StrictOrder 13 model04Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model04Core := orderCheck_sound (by decide +kernel)
  have stopped := model04Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model04Steps model04Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model04Rows, model04Denies⟩]
#print axioms model04Denies
end Path19Model04

namespace Path19Model05
def model05Rows : Rows := [1408, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model05Core : Rows := [1408, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, false, [0, 2, 4, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path19Model05

namespace Path19Model07
def model07Rows : Rows := [1408, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model07Core : Rows := [1408, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, false, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial114.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path19Model07

namespace Path19Model11
def model11Rows : Rows := [1408, 4064, 4064, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 1536, 3969]
private def model11Core : Rows := [2032, 2032, 2032, 2032, 768, 1920, 0, 0, 0, 0, 768, 1984]
private def model11Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model11Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path19Model11

namespace Path20Model11
def model11Rows : Rows := [7552, 8160, 8160, 8160, 8160, 5632, 7936, 0, 0, 4096, 0, 5120, 0]
private def model11Core : Rows := [3968, 4064, 4064, 4064, 4064, 2560, 3840, 0, 0, 0, 2560, 0]
private def model11Steps : List (Fin 13 × Fin 13) := [(9,12)]
private def model11Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]
private def model11Route : Route :=
  ⟨12, model11Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117.rows, false, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩

theorem model11Denies (order : StrictOrder 13 model11Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model11Core := orderCheck_sound (by decide +kernel)
  have stopped := model11Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial117.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model11Steps model11Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model11Rows, model11Denies⟩]
#print axioms model11Denies
end Path20Model11

namespace Path21Model00
def model00Rows : Rows := [7552, 8160, 8160, 8160, 8160, 7680, 5888, 0, 0, 4096, 0, 5120, 0]
private def model00Core : Rows := [1984, 2016, 2016, 2016, 2016, 1408, 0, 0, 0, 1280, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(9,12), (5,11)]
private def model00Labels : Fin 11 → Fin 13 := ![0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12]
private def model00Route : Route :=
  ⟨11, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107.rows, false, [1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 0]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 11 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨11, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial107.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path21Model00

namespace Path22Model07
def model07Rows : Rows := [1792, 1888, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]
private def model07Core : Rows := [944, 1008, 1008, 2032, 896, 896, 0, 0, 0, 0, 192, 1984]
private def model07Steps : List (Fin 13 × Fin 13) := [(0,12)]
private def model07Labels : Fin 12 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨12, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial131.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial131.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial131.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path22Model07

namespace Path23Model00
def model00Rows : Rows := [7936, 1888, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]
private def model00Core : Rows := [3968, 992, 3040, 3040, 4064, 896, 896, 0, 0, 0, 2176, 0]
private def model00Steps : List (Fin 13 × Fin 13) := [(7,12)]
private def model00Labels : Fin 12 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]
private def model00Route : Route :=
  ⟨12, model00Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial131.rows, false, [1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 0]⟩

theorem model00Denies (order : StrictOrder 13 model00Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 12 model00Core := orderCheck_sound (by decide +kernel)
  have stopped := model00Route.denies (by decide +kernel) typed
    ⟨12, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial131.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial131.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model00Steps model00Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model00Rows, model00Denies⟩]
#print axioms model00Denies
end Path23Model00

namespace Path34Model01
def model01Rows : Rows := [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model01Core : Rows := [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial198.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial198.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial198.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path34Model01

namespace Path34Model02
def model02Rows : Rows := [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model02Core : Rows := [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]
private def model02Steps : List (Fin 13 × Fin 13) := []
private def model02Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model02Route : Route :=
  ⟨13, model02Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial198.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model02Denies (order : StrictOrder 13 model02Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model02Core := orderCheck_sound (by decide +kernel)
  have stopped := model02Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial198.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial198.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model02Steps model02Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model02Rows, model02Denies⟩]
#print axioms model02Denies
end Path34Model02

namespace Path34Model05
def model05Rows : Rows := [8064, 6112, 6000, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model05Core : Rows := [8064, 6112, 6000, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]
private def model05Steps : List (Fin 13 × Fin 13) := []
private def model05Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model05Route : Route :=
  ⟨13, model05Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial200.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model05Denies (order : StrictOrder 13 model05Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model05Core := orderCheck_sound (by decide +kernel)
  have stopped := model05Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial200.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial200.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model05Steps model05Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model05Rows, model05Denies⟩]
#print axioms model05Denies
end Path34Model05

namespace Path34Model06
def model06Rows : Rows := [8064, 6112, 6000, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model06Core : Rows := [8064, 6112, 6000, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial200.rows, false, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial200.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial200.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path34Model06

namespace Path36Model06
def model06Rows : Rows := [8064, 6128, 6128, 8176, 4480, 384, 1536, 0, 0, 0, 0, 4608, 0]
private def model06Core : Rows := [8064, 6128, 6128, 8176, 4480, 384, 1536, 0, 0, 0, 0, 4608, 0]
private def model06Steps : List (Fin 13 × Fin 13) := []
private def model06Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model06Route : Route :=
  ⟨13, model06Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial214.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model06Denies (order : StrictOrder 13 model06Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model06Core := orderCheck_sound (by decide +kernel)
  have stopped := model06Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial214.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial214.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model06Steps model06Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model06Rows, model06Denies⟩]
#print axioms model06Denies
end Path36Model06

namespace Path36Model07
def model07Rows : Rows := [8064, 6128, 6128, 8176, 384, 4480, 1536, 0, 0, 0, 0, 4608, 0]
private def model07Core : Rows := [8064, 6128, 6128, 8176, 384, 4480, 1536, 0, 0, 0, 0, 4608, 0]
private def model07Steps : List (Fin 13 × Fin 13) := []
private def model07Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model07Route : Route :=
  ⟨13, model07Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial214.rows, false, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model07Denies (order : StrictOrder 13 model07Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model07Core := orderCheck_sound (by decide +kernel)
  have stopped := model07Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial214.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial214.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model07Steps model07Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model07Rows, model07Denies⟩]
#print axioms model07Denies
end Path36Model07

namespace Path41Model01
def model01Rows : Rows := [1984, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536]
private def model01Core : Rows := [1984, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536]
private def model01Steps : List (Fin 13 × Fin 13) := []
private def model01Labels : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
private def model01Route : Route :=
  ⟨13, model01Core, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial240.rows, false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

theorem model01Denies (order : StrictOrder 13 model01Rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let typed : StrictOrder 13 model01Core := orderCheck_sound (by decide +kernel)
  have stopped := model01Route.denies (by decide +kernel) typed
    ⟨13, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial240.rows, ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial240.denies⟩ rfl rfl (orderCheck_sound (by decide +kernel))
  exact denies_of_checked_beat_core order typed model01Steps model01Labels
    (by decide +kernel) (by decide +kernel) stopped

def models : List DenialModel := [⟨13, model01Rows, model01Denies⟩]
#print axioms model01Denies
end Path41Model01

def models : List DenialModel := (((((Path00Model01.models ++ Path01Model01.models) ++ (Path01Model03.models ++ Path01Model05.models)) ++ ((Path01Model10.models ++ Path02Model05.models) ++ (Path03Model05.models ++ (Path03Model08.models ++ Path04Model00.models)))) ++ (((Path06Model01.models ++ Path06Model03.models) ++ (Path06Model09.models ++ Path08Model04.models)) ++ ((Path08Model08.models ++ Path14Model03.models) ++ (Path15Model00.models ++ (Path17Model01.models ++ Path17Model04.models))))) ++ ((((Path17Model07.models ++ Path19Model00.models) ++ (Path19Model01.models ++ Path19Model02.models)) ++ ((Path19Model04.models ++ Path19Model05.models) ++ (Path19Model07.models ++ (Path19Model11.models ++ Path20Model11.models)))) ++ (((Path21Model00.models ++ Path22Model07.models) ++ (Path23Model00.models ++ (Path34Model01.models ++ Path34Model02.models))) ++ ((Path34Model05.models ++ Path34Model06.models) ++ (Path36Model06.models ++ (Path36Model07.models ++ Path41Model01.models))))))

def expected : List (Nat × Rows) := [(13, [1664, 1920, 1984, 2016, 4064, 1920, 1792, 0, 0, 0, 0, 768, 3969]), (13, [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1664, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 640, 4032]), (13, [1664, 8064, 6080, 6112, 8160, 1920, 5888, 0, 0, 0, 0, 4224, 0]), (13, [7808, 6016, 6080, 6112, 8160, 6016, 5888, 0, 4096, 0, 0, 4608, 0]), (13, [7808, 8064, 6080, 6112, 6112, 6016, 5888, 0, 4096, 0, 0, 4224, 0]), (13, [1792, 3968, 1984, 2016, 2016, 1920, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 8064, 8128, 6112, 6112, 1920, 5888, 0, 0, 0, 0, 4224, 0]), (13, [7936, 8064, 6080, 6112, 6112, 6016, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 1920, 4032, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [1792, 1920, 4032, 1888, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4072]), (13, [1792, 6016, 8128, 8032, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 6016, 8128, 1888, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [7936, 8064, 6080, 5984, 6112, 5888, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [1792, 1984, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7936, 6080, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [3968, 1984, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0, 384, 4068]), (13, [8064, 6080, 8032, 6112, 6112, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (12, [1408, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0, 1953]), (13, [1408, 8160, 8160, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 8160, 4064, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 4064, 8160, 8160, 4064, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 8160, 4064, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 4064, 8160, 4064, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 4064, 4064, 8160, 8160, 1536, 3840, 0, 0, 0, 0, 1280, 3872]), (13, [1408, 4064, 4064, 4064, 4064, 1536, 3840, 0, 0, 0, 0, 1536, 3969]), (13, [7552, 8160, 8160, 8160, 8160, 5632, 7936, 0, 0, 4096, 0, 5120, 0]), (13, [7552, 8160, 8160, 8160, 8160, 7680, 5888, 0, 0, 4096, 0, 5120, 0]), (13, [1792, 1888, 2016, 2016, 4064, 1792, 1792, 0, 0, 0, 0, 384, 3969]), (13, [7936, 1888, 6112, 6112, 8160, 1792, 1792, 4096, 0, 0, 0, 4352, 0]), (13, [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4000]), (13, [3968, 2016, 1904, 2032, 1792, 1792, 1792, 0, 0, 0, 0, 384, 4032]), (13, [8064, 6112, 6000, 8176, 1792, 5888, 1792, 0, 0, 0, 0, 4224, 0]), (13, [8064, 6112, 6000, 8176, 1792, 1792, 5888, 0, 0, 0, 0, 4224, 0]), (13, [8064, 6128, 6128, 8176, 4480, 384, 1536, 0, 0, 0, 0, 4608, 0]), (13, [8064, 6128, 6128, 8176, 384, 4480, 1536, 0, 0, 0, 0, 4608, 0]), (13, [1984, 8128, 6112, 6112, 8160, 5888, 1536, 0, 0, 0, 0, 5696, 1536])]

theorem count : models.length = 37 := rfl
theorem original_keys : DenialModel.keys models = expected := rfl
#print axioms count
#print axioms original_keys
end MarkedKeysBatch007

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
