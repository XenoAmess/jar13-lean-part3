module

public import FiniteTopologyR865OrdinaryEightElevenHeightOneModels
public import FiniteTopologyR865OrdinaryEightTenCoreModelProfiles
public import ThirteenElevenCoreRealizedCatalogue

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology
open ThirteenElevenCore.FinalRoutes (models catalogueRows rejected)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem no_eleven_canonical_model_has_deep_target {r : Rows} (known : r ∈ models)
    (ord : StrictOrder 13 r) {b : Nat} :
    ¬ HasAtlasProfile (ofRows ord 12) 8 1 b 2 := by
  intro deep
  obtain inSeven | inResidual := List.mem_append.mp known
  · obtain ⟨other,checked,_,_⟩ := ThirteenElevenCore.FinalRoutes.each_row_realized inSeven
    have equalOrder : other = ord := Subsingleton.elim _ _
    have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
    omega
  · simp only [rejected,List.mem_cons,List.not_mem_nil,or_false] at inResidual
    rcases inResidual with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eleven_core_height_one_model00_excludes_deep ord deep
    · exact eleven_core_height_one_model01_excludes_deep ord deep
    · exact eleven_core_height_one_model02_excludes_deep ord deep
    · exact eleven_core_height_one_model03_excludes_deep ord deep
    · exact eleven_core_height_one_model04_excludes_deep ord deep
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q05.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q06.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q07.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q08.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q09.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q10.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q11.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q12.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q13.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q14.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q15.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q16.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q17.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q18.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q19.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q20.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q21.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q22.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q23.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q24.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q25.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q26.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q27.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q28.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q29.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q30.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q31.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q32.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q33.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q34.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q35.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q36.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q37.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q38.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q39.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q40.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q41.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      have same := atlas_target_depth_eq _ (equalOrder ▸ checked) deep
      omega

#print axioms no_eleven_canonical_model_has_deep_target

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
