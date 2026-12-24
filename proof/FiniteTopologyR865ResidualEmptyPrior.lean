module

public import FiniteTopologyR865FourRoofActualProjectedBaseExamples
public import FiniteTopologyR865FourRoofOriginalEmptyProjectedBaseMasks
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0016To0020
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0022To0027
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0028To0031
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0032To0036
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0037To0040
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0041To0046
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0047To0050
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0051To0054
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0055To0058
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0059To0062
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0063To0063
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0064To0071
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0072To0081
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0084To0091
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0092To0101
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0102To0111
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0112To0121
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0125To0132
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0133To0140
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0141To0148
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0149To0159
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0160To0168
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0169To0180
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0181To0188
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0189To0196
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0197To0204
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0205To0213
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0215To0222
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0223To0230
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0231To0238
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0239To0246
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0247To0254
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0255To0262
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0263To0270
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0271To0278
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0279To0286
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0287To0294
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0295To0302
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0303To0310
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0311To0318
public import FiniteTopologyR865FourRoofEmptyProjectedBasesOriginalRanks0319To0319

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee EmptyProjectedBases
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def Inactive (xs : List Rows) : Prop :=
  ∀ b ∈ xs, ProjectedGeometry.{u} b []

theorem combine {xs ys : List Rows} (a : Inactive.{u} xs) (b : Inactive.{u} ys) :
    Inactive.{u} (xs ++ ys) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact a r h
  · exact b r h

theorem early : Inactive.{u} originalExcludedEarlyBases.toList := by
  intro b hit
  exact projected_geometry_of_early_empty_base (Array.mem_def.mpr hit)

theorem of_checked {bases : Array Rows}
    (checked : checkWideRoofPairRange 7 4 0 (2^7 * 2^7) bases [] = true) :
    Inactive.{u} bases.toList := by
  intro b hit
  have one : checkWideRoofPairRange 7 4 0 (2^7 * 2^7) #[b] [] = true := by
    unfold checkWideRoofPairRange at checked ⊢
    apply Array.all_eq_true'.mpr
    intro candidate member
    rw [Array.mem_singleton.mp member]
    exact Array.all_eq_true'.mp checked b (Array.mem_def.mpr hit)
  let part : WideRoofPairRange 7 4 #[b] := ⟨0, 2^7 * 2^7, [], one⟩
  apply ProjectedGeometry.of_full_interval part rfl rfl
  intro row impossible
  simp [part] at impossible

theorem routed_of_two_lists {whole active excluded : List Rows} {mask : List Bool}
    {models : List (Nat × Rows)}
    (full : (whole.zip mask).map Prod.fst = whole)
    (yes : ((whole.zip mask).filter Prod.snd).map Prod.fst = active)
    (no : ((whole.zip mask).filter (fun e => !e.2)).map Prod.fst = excluded)
    (dismissed : Inactive.{u} excluded)
    (pending : ∀ b ∈ active, ProjectedGeometry.{u} b models) :
    ∀ b ∈ whole, ProjectedGeometry.{u} b models := by
  intro b hit
  rw [← full] at hit
  obtain ⟨e, listed, rfl⟩ := List.mem_map.mp hit
  by_cases h : e.2 = true
  · apply pending
    rw [← yes]
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨listed,h⟩,rfl⟩
  · have off : e.1 ∈ excluded := by
      rw [← no]
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨listed,by simp [h]⟩,rfl⟩
    exact ProjectedGeometry.extend (dismissed _ off) (by simp)

def priorEmpty : List Rows := (((((originalExcludedEarlyBases.toList ++ OriginalRanks0016To0020.original.toList) ++ (OriginalRanks0022To0027.original.toList ++ (OriginalRanks0028To0031.original.toList ++ OriginalRanks0032To0036.original.toList))) ++ ((OriginalRanks0037To0040.original.toList ++ OriginalRanks0041To0046.original.toList) ++ (OriginalRanks0047To0050.original.toList ++ (OriginalRanks0051To0054.original.toList ++ OriginalRanks0055To0058.original.toList)))) ++ (((OriginalRanks0059To0062.original.toList ++ OriginalRanks0063To0063.original.toList) ++ (OriginalRanks0064To0071.original.toList ++ (OriginalRanks0072To0081.original.toList ++ OriginalRanks0084To0091.original.toList))) ++ ((OriginalRanks0092To0101.original.toList ++ (OriginalRanks0102To0111.original.toList ++ OriginalRanks0112To0121.original.toList)) ++ (OriginalRanks0125To0132.original.toList ++ (OriginalRanks0133To0140.original.toList ++ OriginalRanks0141To0148.original.toList))))) ++ ((((OriginalRanks0149To0159.original.toList ++ OriginalRanks0160To0168.original.toList) ++ (OriginalRanks0169To0180.original.toList ++ (OriginalRanks0181To0188.original.toList ++ OriginalRanks0189To0196.original.toList))) ++ ((OriginalRanks0197To0204.original.toList ++ OriginalRanks0205To0213.original.toList) ++ (OriginalRanks0215To0222.original.toList ++ (OriginalRanks0223To0230.original.toList ++ OriginalRanks0231To0238.original.toList)))) ++ (((OriginalRanks0239To0246.original.toList ++ OriginalRanks0247To0254.original.toList) ++ (OriginalRanks0255To0262.original.toList ++ (OriginalRanks0263To0270.original.toList ++ OriginalRanks0271To0278.original.toList))) ++ ((OriginalRanks0279To0286.original.toList ++ (OriginalRanks0287To0294.original.toList ++ OriginalRanks0295To0302.original.toList)) ++ (OriginalRanks0303To0310.original.toList ++ (OriginalRanks0311To0318.original.toList ++ OriginalRanks0319To0319.original.toList))))))

theorem inactive_prior : Inactive.{u} priorEmpty :=
  (combine (combine (combine (combine (combine early (of_checked OriginalRanks0016To0020.empty_full_range)) (combine (of_checked OriginalRanks0022To0027.empty_full_range) (combine (of_checked OriginalRanks0028To0031.empty_full_range) (of_checked OriginalRanks0032To0036.empty_full_range)))) (combine (combine (of_checked OriginalRanks0037To0040.empty_full_range) (of_checked OriginalRanks0041To0046.empty_full_range)) (combine (of_checked OriginalRanks0047To0050.empty_full_range) (combine (of_checked OriginalRanks0051To0054.empty_full_range) (of_checked OriginalRanks0055To0058.empty_full_range))))) (combine (combine (combine (of_checked OriginalRanks0059To0062.empty_full_range) (of_checked OriginalRanks0063To0063.empty_full_range)) (combine (of_checked OriginalRanks0064To0071.empty_full_range) (combine (of_checked OriginalRanks0072To0081.empty_full_range) (of_checked OriginalRanks0084To0091.empty_full_range)))) (combine (combine (of_checked OriginalRanks0092To0101.empty_full_range) (combine (of_checked OriginalRanks0102To0111.empty_full_range) (of_checked OriginalRanks0112To0121.empty_full_range))) (combine (of_checked OriginalRanks0125To0132.empty_full_range) (combine (of_checked OriginalRanks0133To0140.empty_full_range) (of_checked OriginalRanks0141To0148.empty_full_range)))))) (combine (combine (combine (combine (of_checked OriginalRanks0149To0159.empty_full_range) (of_checked OriginalRanks0160To0168.empty_full_range)) (combine (of_checked OriginalRanks0169To0180.empty_full_range) (combine (of_checked OriginalRanks0181To0188.empty_full_range) (of_checked OriginalRanks0189To0196.empty_full_range)))) (combine (combine (of_checked OriginalRanks0197To0204.empty_full_range) (of_checked OriginalRanks0205To0213.empty_full_range)) (combine (of_checked OriginalRanks0215To0222.empty_full_range) (combine (of_checked OriginalRanks0223To0230.empty_full_range) (of_checked OriginalRanks0231To0238.empty_full_range))))) (combine (combine (combine (of_checked OriginalRanks0239To0246.empty_full_range) (of_checked OriginalRanks0247To0254.empty_full_range)) (combine (of_checked OriginalRanks0255To0262.empty_full_range) (combine (of_checked OriginalRanks0263To0270.empty_full_range) (of_checked OriginalRanks0271To0278.empty_full_range)))) (combine (combine (of_checked OriginalRanks0279To0286.empty_full_range) (combine (of_checked OriginalRanks0287To0294.empty_full_range) (of_checked OriginalRanks0295To0302.empty_full_range))) (combine (of_checked OriginalRanks0303To0310.empty_full_range) (combine (of_checked OriginalRanks0311To0318.empty_full_range) (of_checked OriginalRanks0319To0319.empty_full_range)))))))

theorem count_prior : priorEmpty.length = 287 := by decide +kernel

#print axioms combine
#print axioms of_checked
#print axioms routed_of_two_lists
#print axioms count_prior
#print axioms inactive_prior

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
