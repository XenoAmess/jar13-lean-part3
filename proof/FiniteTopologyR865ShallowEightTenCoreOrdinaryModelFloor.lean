module

public import ThirteenTenCoreRealizedCatalogue
public import ThirteenShallowEightFourPositiveCatalogue
public import ThirteenShallowEightFivePositiveCatalogue
public import ThirteenShallowEightSixPositiveCatalogue

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology
open ThirteenTenCore.FinalRoutes (models catalogueRows rejected)

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem canonical_model_has_ordinary_target_at_least_four {r : Rows} (known : r ∈ models)
    (ord : StrictOrder 13 r) :
    ∃ b ≥ 4, HasAtlasProfile (ofRows ord 12) 8 1 b 1 := by
  obtain inSeven | inLower := List.mem_append.mp known
  · obtain ⟨other,checked,_,_⟩ := ThirteenTenCore.FinalRoutes.each_row_realized inSeven
    have equalOrder : other = ord := Subsingleton.elim _ _
    exact ⟨7,by decide,equalOrder ▸ checked⟩
  · simp only [rejected,List.mem_cons,List.not_mem_nil,or_false] at inLower
    rcases inLower with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have listed : ThirteenTenCore.EndpointExclusion.Q00.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q01.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q02.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q03.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q04.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q05.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q06.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q07.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q08.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q09.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q10.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q11.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q12.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q13.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q14.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q15.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q16.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q17.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q18.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,by decide,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q19.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,by decide,equalOrder ▸ checked⟩

#print axioms canonical_model_has_ordinary_target_at_least_four

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
