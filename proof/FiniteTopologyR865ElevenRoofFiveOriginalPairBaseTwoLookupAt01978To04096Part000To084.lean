module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes
public import FiniteTopologyR865OriginalElevenRoofFiveIndexedRoutesAt00032To00064
public import FiniteTopologyR865OriginalElevenRoofFiveIndexedRoutesAt00160To00224
public import FiniteTopologyR865OriginalElevenRoofFiveIndexedRoutesAt00096To00160
public import FiniteTopologyR865OriginalElevenRoofFiveIndexedRoutesAt00000To00016
public import FiniteTopologyR865OriginalElevenRoofFiveIndexedRoutesAt00016To00032
public import FiniteTopologyR865OriginalElevenRoofFiveIndexedRoutesAt00064To00096
public import FiniteTopologyR865OriginalElevenRoofFiveIndexedRoutesAt00288To00352
public import FiniteTopologyR865OriginalElevenRoofFiveIndexedRoutesAt00224To00288

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01978To04096.Part000To084

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route000 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.get (⟨13, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length)

theorem route000_original : route000 = (25, ⟨[192, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route000_checked : permutationCheck 11 route000.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.checked _ (List.get_mem _ (⟨13, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length))

def route001 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨27, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route001_original : route001 = (54, ⟨[192, 192, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 192, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route001_checked : permutationCheck 11 route001.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨27, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route002 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨46, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route002_original : route002 = (41, ⟨[192, 320, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 320, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route002_checked : permutationCheck 11 route002.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨46, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route003 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨52, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route003_original : route003 = (63, ⟨[192, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route003_checked : permutationCheck 11 route003.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨52, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route004 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨52, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route004_original : route004 = (41, ⟨[192, 832, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 320, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9]⟩) := rfl

theorem route004_checked : permutationCheck 11 route004.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨52, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route005 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨61, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route005_original : route005 = (63, ⟨[192, 960, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9]⟩) := rfl

theorem route005_checked : permutationCheck 11 route005.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨61, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route006 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨22, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route006_original : route006 = (36, ⟨[192, 1088, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1088, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route006_checked : permutationCheck 11 route006.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨22, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route007 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.get (⟨11, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length)

theorem route007_original : route007 = (24, ⟨[192, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route007_checked : permutationCheck 11 route007.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.checked _ (List.get_mem _ (⟨11, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length))

def route008 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨25, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route008_original : route008 = (53, ⟨[192, 1216, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 1216, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route008_checked : permutationCheck 11 route008.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨25, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route009 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨44, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route009_original : route009 = (40, ⟨[192, 1344, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 1344, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route009_checked : permutationCheck 11 route009.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨44, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route010 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨50, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route010_original : route010 = (61, ⟨[192, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route010_checked : permutationCheck 11 route010.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨50, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route011 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨18, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route011_original : route011 = (34, ⟨[192, 1600, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1600, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route011_checked : permutationCheck 11 route011.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨18, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route012 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.get (⟨6, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length)

theorem route012_original : route012 = (21, ⟨[192, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route012_checked : permutationCheck 11 route012.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.checked _ (List.get_mem _ (⟨6, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length))

def route013 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨20, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route013_original : route013 = (50, ⟨[192, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route013_checked : permutationCheck 11 route013.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨20, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route014 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨54, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route014_original : route014 = (36, ⟨[192, 1856, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1088, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route014_checked : permutationCheck 11 route014.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨54, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route015 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨39, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route015_original : route015 = (34, ⟨[192, 1856, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1600, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route015_checked : permutationCheck 11 route015.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨39, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route016 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨10, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route016_original : route016 = (29, ⟨[192, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [960, 960, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7]⟩) := rfl

theorem route016_checked : permutationCheck 11 route016.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨10, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route017 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00000To00016.links.get (⟨7, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00000To00016.links.length)

theorem route017_original : route017 = (6, ⟨[192, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route017_checked : permutationCheck 11 route017.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00000To00016.checked _ (List.get_mem _ (⟨7, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00000To00016.links.length))

def route018 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨63, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route018_original : route018 = (54, ⟨[192, 1984, 192, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 192, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route018_checked : permutationCheck 11 route018.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨63, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route019 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨59, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route019_original : route019 = (53, ⟨[192, 1984, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 1216, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route019_checked : permutationCheck 11 route019.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨59, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route020 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨45, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route020_original : route020 = (50, ⟨[192, 1984, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route020_checked : permutationCheck 11 route020.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨45, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route021 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.get (⟨13, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.length)

theorem route021_original : route021 = (6, ⟨[192, 1984, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route021_checked : permutationCheck 11 route021.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.checked _ (List.get_mem _ (⟨13, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.length))

def route022 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨11, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route022_original : route022 = (45, ⟨[192, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route022_checked : permutationCheck 11 route022.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨11, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route023 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.get (⟨21, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length)

theorem route023_original : route023 = (38, ⟨[320, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [320, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route023_checked : permutationCheck 11 route023.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.checked _ (List.get_mem _ (⟨21, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length))

def route024 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.get (⟨19, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length)

theorem route024_original : route024 = (33, ⟨[320, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [576, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10]⟩) := rfl

theorem route024_checked : permutationCheck 11 route024.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.checked _ (List.get_mem _ (⟨19, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length))

def route025 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.get (⟨2, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.length)

theorem route025_original : route025 = (12, ⟨[320, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], [320, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route025_checked : permutationCheck 11 route025.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.checked _ (List.get_mem _ (⟨2, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.length))

def route026 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.get (⟨1, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length)

theorem route026_original : route026 = (21, ⟨[320, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]⟩) := rfl

theorem route026_checked : permutationCheck 11 route026.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.checked _ (List.get_mem _ (⟨1, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length))

def route027 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.get (⟨14, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length)

theorem route027_original : route027 = (12, ⟨[320, 1984, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [320, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route027_checked : permutationCheck 11 route027.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.checked _ (List.get_mem _ (⟨14, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length))

def route028 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨36, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route028_original : route028 = (110, ⟨[384, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [384, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route028_checked : permutationCheck 11 route028.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨36, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route029 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨34, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route029_original : route029 = (108, ⟨[384, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [384, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route029_checked : permutationCheck 11 route029.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨34, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route030 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨0, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route030_original : route030 = (82, ⟨[384, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], [384, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route030_checked : permutationCheck 11 route030.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨0, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route031 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨16, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route031_original : route031 = (95, ⟨[384, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [384, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route031_checked : permutationCheck 11 route031.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨16, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route032 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨29, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route032_original : route032 = (82, ⟨[384, 1984, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [384, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route032_checked : permutationCheck 11 route032.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨29, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route033 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨9, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route033_original : route033 = (63, ⟨[448, 192, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route033_checked : permutationCheck 11 route033.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨9, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route034 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨32, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route034_original : route034 = (38, ⟨[448, 320, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [320, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route034_checked : permutationCheck 11 route034.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨32, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route035 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.get (⟨23, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length)

theorem route035_original : route035 = (28, ⟨[448, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [448, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route035_checked : permutationCheck 11 route035.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.checked _ (List.get_mem _ (⟨23, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length))

def route036 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨37, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route036_original : route036 = (58, ⟨[448, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [448, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route036_checked : permutationCheck 11 route036.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨37, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route037 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨48, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route037_original : route037 = (67, ⟨[448, 448, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1984, 448, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route037_checked : permutationCheck 11 route037.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨48, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route038 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨3, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route038_original : route038 = (41, ⟨[448, 576, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 320, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8]⟩) := rfl

theorem route038_checked : permutationCheck 11 route038.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨3, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route039 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨18, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route039_original : route039 = (64, ⟨[448, 704, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0], [448, 704, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route039_checked : permutationCheck 11 route039.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨18, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route040 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨39, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route040_original : route040 = (68, ⟨[448, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], [960, 1472, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route040_checked : permutationCheck 11 route040.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨39, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route041 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨61, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route041_original : route041 = (38, ⟨[448, 1088, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [320, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8]⟩) := rfl

theorem route041_checked : permutationCheck 11 route041.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨61, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route042 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨7, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route042_original : route042 = (62, ⟨[448, 1216, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [1216, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route042_checked : permutationCheck 11 route042.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨7, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route043 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨30, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route043_original : route043 = (37, ⟨[448, 1344, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1344, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route043_checked : permutationCheck 11 route043.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨30, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route044 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.get (⟨21, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length)

theorem route044_original : route044 = (27, ⟨[448, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [448, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route044_checked : permutationCheck 11 route044.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.checked _ (List.get_mem _ (⟨21, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length))

def route045 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨35, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route045_original : route045 = (57, ⟨[448, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [448, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route045_checked : permutationCheck 11 route045.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨35, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route046 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨50, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route046_original : route046 = (69, ⟨[448, 1472, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1984, 1472, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route046_checked : permutationCheck 11 route046.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨50, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route047 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨5, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route047_original : route047 = (38, ⟨[448, 1600, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [320, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 9, 10, 7, 8]⟩) := rfl

theorem route047_checked : permutationCheck 11 route047.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨5, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route048 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨57, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route048_original : route048 = (28, ⟨[448, 1600, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [448, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8]⟩) := rfl

theorem route048_checked : permutationCheck 11 route048.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨57, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route049 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨13, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route049_original : route049 = (27, ⟨[448, 1600, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [448, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8]⟩) := rfl

theorem route049_checked : permutationCheck 11 route049.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨13, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route050 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00000To00016.links.get (⟨10, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00000To00016.links.length)

theorem route050_original : route050 = (7, ⟨[448, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], [448, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route050_checked : permutationCheck 11 route050.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00000To00016.checked _ (List.get_mem _ (⟨10, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00000To00016.links.length))

def route051 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨20, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route051_original : route051 = (63, ⟨[448, 1728, 192, 2016, 2016, 1792, 0, 0, 0, 0, 0], [192, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route051_checked : permutationCheck 11 route051.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨20, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route052 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨16, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route052_original : route052 = (62, ⟨[448, 1728, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0], [1216, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route052_checked : permutationCheck 11 route052.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨16, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route053 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨2, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route053_original : route053 = (59, ⟨[448, 1728, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [960, 960, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8]⟩) := rfl

theorem route053_checked : permutationCheck 11 route053.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨2, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route054 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.get (⟨0, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length)

theorem route054_original : route054 = (18, ⟨[448, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [448, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route054_checked : permutationCheck 11 route054.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.checked _ (List.get_mem _ (⟨0, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length))

def route055 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨14, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route055_original : route055 = (47, ⟨[448, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], [448, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route055_checked : permutationCheck 11 route055.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨14, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route056 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨25, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route056_original : route056 = (27, ⟨[448, 1856, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [448, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 9, 10, 7, 8]⟩) := rfl

theorem route056_checked : permutationCheck 11 route056.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨25, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route057 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨37, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route057_original : route057 = (67, ⟨[448, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1984, 448, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route057_checked : permutationCheck 11 route057.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨37, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route058 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨41, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route058_original : route058 = (69, ⟨[448, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1984, 1472, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route058_checked : permutationCheck 11 route058.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨41, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route059 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.get (⟨16, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length)

theorem route059_original : route059 = (7, ⟨[448, 1984, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [448, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route059_checked : permutationCheck 11 route059.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.checked _ (List.get_mem _ (⟨16, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length))

def route060 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨30, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route060_original : route060 = (47, ⟨[448, 1984, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [448, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route060_checked : permutationCheck 11 route060.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨30, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route061 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.get (⟨55, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length)

theorem route061_original : route061 = (72, ⟨[448, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1984, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route061_checked : permutationCheck 11 route061.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.checked _ (List.get_mem _ (⟨55, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00224To00288.links.length))

def route062 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨2, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route062_original : route062 = (36, ⟨[576, 960, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1088, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9]⟩) := rfl

theorem route062_checked : permutationCheck 11 route062.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨2, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route063 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.get (⟨8, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.length)

theorem route063_original : route063 = (15, ⟨[576, 1088, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], [576, 1088, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route063_checked : permutationCheck 11 route063.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.checked _ (List.get_mem _ (⟨8, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.length))

def route064 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.get (⟨8, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length)

theorem route064_original : route064 = (33, ⟨[576, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [576, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route064_checked : permutationCheck 11 route064.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.checked _ (List.get_mem _ (⟨8, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length))

def route065 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.get (⟨29, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length)

theorem route065_original : route065 = (24, ⟨[576, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10]⟩) := rfl

theorem route065_checked : permutationCheck 11 route065.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.checked _ (List.get_mem _ (⟨29, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length))

def route066 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨4, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route066_original : route066 = (15, ⟨[576, 1984, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [576, 1088, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route066_checked : permutationCheck 11 route066.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨4, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route067 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨23, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route067_original : route067 = (102, ⟨[640, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [640, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route067_checked : permutationCheck 11 route067.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨23, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route068 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨48, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route068_original : route068 = (40, ⟨[704, 832, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [192, 1344, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9]⟩) := rfl

theorem route068_checked : permutationCheck 11 route068.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨48, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route069 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨56, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route069_original : route069 = (62, ⟨[704, 960, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0], [1216, 448, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9]⟩) := rfl

theorem route069_checked : permutationCheck 11 route069.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨56, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route070 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨20, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route070_original : route070 = (33, ⟨[704, 1088, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [576, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]⟩) := rfl

theorem route070_checked : permutationCheck 11 route070.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨20, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route071 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.get (⟨8, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length)

theorem route071_original : route071 = (22, ⟨[704, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [704, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route071_checked : permutationCheck 11 route071.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.checked _ (List.get_mem _ (⟨8, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00032To00064.links.length))

def route072 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨22, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route072_original : route072 = (51, ⟨[704, 1216, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], [704, 1216, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route072_checked : permutationCheck 11 route072.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨22, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route073 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨41, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route073_original : route073 = (37, ⟨[704, 1344, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1344, 448, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10]⟩) := rfl

theorem route073_checked : permutationCheck 11 route073.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨41, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route074 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨47, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route074_original : route074 = (57, ⟨[704, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], [448, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]⟩) := rfl

theorem route074_checked : permutationCheck 11 route074.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨47, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route075 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.get (⟨50, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length)

theorem route075_original : route075 = (33, ⟨[704, 1856, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [576, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9]⟩) := rfl

theorem route075_checked : permutationCheck 11 route075.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.checked _ (List.get_mem _ (⟨50, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00096To00160.links.length))

def route076 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.get (⟨54, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length)

theorem route076_original : route076 = (51, ⟨[704, 1984, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0], [704, 1216, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route076_checked : permutationCheck 11 route076.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.checked _ (List.get_mem _ (⟨54, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00160To00224.links.length))

def route077 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨59, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route077_original : route077 = (114, ⟨[768, 960, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1536, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9]⟩) := rfl

theorem route077_checked : permutationCheck 11 route077.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨59, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route078 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨8, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route078_original : route078 = (90, ⟨[768, 1088, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], [768, 1088, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route078_checked : permutationCheck 11 route078.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨8, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route079 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨46, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route079_original : route079 = (108, ⟨[768, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], [384, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]⟩) := rfl

theorem route079_checked : permutationCheck 11 route079.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨46, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route080 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨54, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route080_original : route080 = (102, ⟨[768, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], [640, 1216, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10]⟩) := rfl

theorem route080_checked : permutationCheck 11 route080.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨54, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route081 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.get (⟨61, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length)

theorem route081_original : route081 = (90, ⟨[768, 1984, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [768, 1088, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩) := rfl

theorem route081_checked : permutationCheck 11 route081.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.checked _ (List.get_mem _ (⟨61, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00288To00352.links.length))

def route082 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.get (⟨23, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length)

theorem route082_original : route082 = (34, ⟨[832, 960, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], [1600, 192, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9]⟩) := rfl

theorem route082_checked : permutationCheck 11 route082.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.checked _ (List.get_mem _ (⟨23, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00064To00096.links.length))

def route083 : Nat × TallRoofRelabeling :=
  FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.get (⟨4, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.length)

theorem route083_original : route083 = (12, ⟨[832, 1088, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], [320, 1600, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9]⟩) := rfl

theorem route083_checked : permutationCheck 11 route083.2 = true :=
  List.all_eq_true.mp FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.checked _ (List.get_mem _ (⟨4, by decide +kernel⟩ : Fin FiniteTopology.R865ElevenRoofFiveIndexedRoutes.At00016To00032.links.length))

def links : List (Nat × TallRoofRelabeling) := [route000, route001, route002, route003, route004, route005, route006, route007, route008, route009, route010, route011, route012, route013, route014, route015, route016, route017, route018, route019, route020, route021, route022, route023, route024, route025, route026, route027, route028, route029, route030, route031, route032, route033, route034, route035, route036, route037, route038, route039, route040, route041, route042, route043, route044, route045, route046, route047, route048, route049, route050, route051, route052, route053, route054, route055, route056, route057, route058, route059, route060, route061, route062, route063, route064, route065, route066, route067, route068, route069, route070, route071, route072, route073, route074, route075, route076, route077, route078, route079, route080, route081, route082, route083]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  simp only [links, List.all_cons, List.all_nil, Bool.true_and, route000_checked, route001_checked, route002_checked, route003_checked, route004_checked, route005_checked, route006_checked, route007_checked, route008_checked, route009_checked, route010_checked, route011_checked, route012_checked, route013_checked, route014_checked, route015_checked, route016_checked, route017_checked, route018_checked, route019_checked, route020_checked, route021_checked, route022_checked, route023_checked, route024_checked, route025_checked, route026_checked, route027_checked, route028_checked, route029_checked, route030_checked, route031_checked, route032_checked, route033_checked, route034_checked, route035_checked, route036_checked, route037_checked, route038_checked, route039_checked, route040_checked, route041_checked, route042_checked, route043_checked, route044_checked, route045_checked, route046_checked, route047_checked, route048_checked, route049_checked, route050_checked, route051_checked, route052_checked, route053_checked, route054_checked, route055_checked, route056_checked, route057_checked, route058_checked, route059_checked, route060_checked, route061_checked, route062_checked, route063_checked, route064_checked, route065_checked, route066_checked, route067_checked, route068_checked, route069_checked, route070_checked, route071_checked, route072_checked, route073_checked, route074_checked, route075_checked, route076_checked, route077_checked, route078_checked, route079_checked, route080_checked, route081_checked, route082_checked, route083_checked]

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01978To04096.Part000To084
