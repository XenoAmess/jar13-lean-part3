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

theorem depth_eq_of_same_stable_category {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] {w s a b k j : Nat}
    (left : OrderCategoryDepthAt P w s a k) (right : OrderCategoryDepthAt P w s b j) :
    k = j := by
  obtain ⟨_,_,stable,h⟩ := left
  obtain ⟨_,_,stable',h'⟩ := right
  exact h.symm.trans h'

theorem atlas_target_depth_eq (M : MarkedOrder.{0}) {a i b b' j j' : Nat}
    (left : HasAtlasProfile M a i b j) (right : HasAtlasProfile M a i b' j') :
    j = j' := by
  classical
  letI : Finite M.Point := left.2.1
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have lp := WeakDeletionProfiles.holds left.2.2.2
  have rp := WeakDeletionProfiles.holds right.2.2.2
  exact depth_eq_of_same_stable_category lp.2.2 rp.2.2

theorem mark_nonbeat_of_depth_two (M : MarkedOrder.{0}) {target : Nat}
    (actual : HasAtlasProfile M 8 1 target 2) : ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
  classical
  intro beat
  letI : Finite M.Point := actual.2.1
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have ends := WeakDeletionProfiles.holds actual.2.2.2
  have same := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp ends.2.1
  have contradiction := depth_eq_of_same_stable_category same ends.2.2
  omega

theorem canonical_model_has_shallow_target {r : Rows} (known : r ∈ models)
    (ord : StrictOrder 13 r) :
    ∃ b, HasAtlasProfile (ofRows ord 12) 8 1 b 1 := by
  obtain inSeven | inLower := List.mem_append.mp known
  · obtain ⟨other,checked,_,_⟩ := ThirteenTenCore.FinalRoutes.each_row_realized inSeven
    have equalOrder : other = ord := Subsingleton.elim _ _
    exact ⟨7,equalOrder ▸ checked⟩
  · simp only [rejected,List.mem_cons,List.not_mem_nil,or_false] at inLower
    rcases inLower with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have listed : ThirteenTenCore.EndpointExclusion.Q00.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q01.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q02.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q03.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q04.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q05.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q06.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q07.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q08.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q09.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q10.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q11.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q12.sourceRows ∈ ThirteenShallowEightLowerTargets.Four.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Four.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨4,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q13.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q14.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q15.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q16.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨6,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q17.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q18.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,equalOrder ▸ checked⟩
    · have listed : ThirteenTenCore.EndpointExclusion.Q19.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized listed
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ⟨5,equalOrder ▸ checked⟩

theorem no_canonical_model_has_deep_target {r : Rows} (known : r ∈ models)
    (ord : StrictOrder 13 r) {b : Nat} :
    ¬ HasAtlasProfile (ofRows ord 12) 8 1 b 2 := by
  intro deep
  obtain ⟨_,shallow⟩ := canonical_model_has_shallow_target known ord
  have conflicting := atlas_target_depth_eq _ shallow deep
  omega

#print axioms depth_eq_of_same_stable_category
#print axioms atlas_target_depth_eq
#print axioms mark_nonbeat_of_depth_two
#print axioms canonical_model_has_shallow_target
#print axioms no_canonical_model_has_deep_target

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
