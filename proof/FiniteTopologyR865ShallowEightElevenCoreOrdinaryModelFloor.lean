module

public import FiniteTopologyR865OrdinaryEightElevenHeightOneModels
public import FiniteTopologyR865OrdinaryEightTenCoreModelProfiles
public import ThirteenElevenCoreRealizedCatalogue

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology FiniteTopology.WeakTwoBlockDrop
open ThirteenElevenCore.FinalRoutes (models catalogueRows rejected)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem ordinary_floor_from_existing_profile (M : MarkedOrder.{0}) {a i b c j k : Nat}
    (lower : 5 ≤ c) (known : HasAtlasProfile M a i c k)
    (actual : HasAtlasProfile M a i b j) : 5 ≤ b := by
  classical
  letI : Finite M.Point := known.2.1
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have old := (WeakDeletionProfiles.holds known.2.2.2).2.2.1
  have candidate := (WeakDeletionProfiles.holds actual.2.2.2).2.2.1
  exact lower.trans (Nat.le_of_not_gt fun less => old.2 b less candidate.1)

theorem nonbeat_mark_of_strict_ordinary_drop (M : MarkedOrder.{0}) {a i b j : Nat}
    (drop : b < a) (actual : HasAtlasProfile M a i b j) : ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
  classical
  intro beat
  letI : Finite M.Point := actual.2.1
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have data := WeakDeletionProfiles.holds actual.2.2.2
  have moved := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp data.2.1
  exact moved.1.2 b drop data.2.2.1.1

private theorem cases00_floor
    (ord : StrictOrder 13 ThirteenElevenCore.EndpointExclusion.Q00.sourceRows) {b j : Nat}
    (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 5 ≤ b := by
  have equalOrder : ord = ThirteenElevenCore.EndpointExclusion.Q00.sourceOrder := Subsingleton.elim _ _
  subst ord
  have data := MarkedOrder.WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let iso : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q00.targetOrder ≃o
      {z : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q00.sourceOrder //
        z ≠ (show CategoryOrder ThirteenElevenCore.EndpointExclusion.Q00.sourceOrder from (12 : Fin 13))} :=
    deleteMarkOrderIso ThirteenElevenCore.EndpointExclusion.Q00.sourceOrder ThirteenElevenCore.EndpointExclusion.Q00.targetOrder 12 (by decide +kernel)
  have lower := ThirteenShallowEightSeven.ordinary_lower_of_cycle_bank ThirteenElevenCore.EndpointExclusion.Q00.targetOrder
    ThirteenElevenCore.EndpointExclusion.Q00.tips ThirteenElevenCore.EndpointExclusion.Q00.witness ThirteenElevenCore.EndpointExclusion.Q00.valid
    (data.2.2.1.1.of_homotopyEquiv (lowerSetHomeomorph iso).toHomotopyEquiv)
  omega

private theorem cases01_floor
    (ord : StrictOrder 13 ThirteenElevenCore.EndpointExclusion.Q01.sourceRows) {b j : Nat}
    (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 5 ≤ b := by
  have equalOrder : ord = ThirteenElevenCore.EndpointExclusion.Q01.sourceOrder := Subsingleton.elim _ _
  subst ord
  have data := MarkedOrder.WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let iso : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q01.targetOrder ≃o
      {z : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q01.sourceOrder //
        z ≠ (show CategoryOrder ThirteenElevenCore.EndpointExclusion.Q01.sourceOrder from (12 : Fin 13))} :=
    deleteMarkOrderIso ThirteenElevenCore.EndpointExclusion.Q01.sourceOrder ThirteenElevenCore.EndpointExclusion.Q01.targetOrder 12 (by decide +kernel)
  have lower := ThirteenShallowEightSeven.ordinary_lower_of_cycle_bank ThirteenElevenCore.EndpointExclusion.Q01.targetOrder
    ThirteenElevenCore.EndpointExclusion.Q01.tips ThirteenElevenCore.EndpointExclusion.Q01.witness ThirteenElevenCore.EndpointExclusion.Q01.valid
    (data.2.2.1.1.of_homotopyEquiv (lowerSetHomeomorph iso).toHomotopyEquiv)
  omega

private theorem cases02_floor
    (ord : StrictOrder 13 ThirteenElevenCore.EndpointExclusion.Q02.sourceRows) {b j : Nat}
    (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 5 ≤ b := by
  have equalOrder : ord = ThirteenElevenCore.EndpointExclusion.Q02.sourceOrder := Subsingleton.elim _ _
  subst ord
  have data := MarkedOrder.WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let iso : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q02.targetOrder ≃o
      {z : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q02.sourceOrder //
        z ≠ (show CategoryOrder ThirteenElevenCore.EndpointExclusion.Q02.sourceOrder from (12 : Fin 13))} :=
    deleteMarkOrderIso ThirteenElevenCore.EndpointExclusion.Q02.sourceOrder ThirteenElevenCore.EndpointExclusion.Q02.targetOrder 12 (by decide +kernel)
  have lower := ThirteenShallowEightSeven.ordinary_lower_of_cycle_bank ThirteenElevenCore.EndpointExclusion.Q02.targetOrder
    ThirteenElevenCore.EndpointExclusion.Q02.tips ThirteenElevenCore.EndpointExclusion.Q02.witness ThirteenElevenCore.EndpointExclusion.Q02.valid
    (data.2.2.1.1.of_homotopyEquiv (lowerSetHomeomorph iso).toHomotopyEquiv)
  omega

private theorem cases03_floor
    (ord : StrictOrder 13 ThirteenElevenCore.EndpointExclusion.Q03.sourceRows) {b j : Nat}
    (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 5 ≤ b := by
  have equalOrder : ord = ThirteenElevenCore.EndpointExclusion.Q03.sourceOrder := Subsingleton.elim _ _
  subst ord
  have data := MarkedOrder.WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let iso : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q03.targetOrder ≃o
      {z : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q03.sourceOrder //
        z ≠ (show CategoryOrder ThirteenElevenCore.EndpointExclusion.Q03.sourceOrder from (12 : Fin 13))} :=
    deleteMarkOrderIso ThirteenElevenCore.EndpointExclusion.Q03.sourceOrder ThirteenElevenCore.EndpointExclusion.Q03.targetOrder 12 (by decide +kernel)
  have lower := ThirteenShallowEightSeven.ordinary_lower_of_cycle_bank ThirteenElevenCore.EndpointExclusion.Q03.targetOrder
    ThirteenElevenCore.EndpointExclusion.Q03.tips ThirteenElevenCore.EndpointExclusion.Q03.witness ThirteenElevenCore.EndpointExclusion.Q03.valid
    (data.2.2.1.1.of_homotopyEquiv (lowerSetHomeomorph iso).toHomotopyEquiv)
  omega

private theorem cases04_floor
    (ord : StrictOrder 13 ThirteenElevenCore.EndpointExclusion.Q04.sourceRows) {b j : Nat}
    (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 5 ≤ b := by
  have equalOrder : ord = ThirteenElevenCore.EndpointExclusion.Q04.sourceOrder := Subsingleton.elim _ _
  subst ord
  have data := MarkedOrder.WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let iso : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q04.targetOrder ≃o
      {z : CategoryOrder ThirteenElevenCore.EndpointExclusion.Q04.sourceOrder //
        z ≠ (show CategoryOrder ThirteenElevenCore.EndpointExclusion.Q04.sourceOrder from (12 : Fin 13))} :=
    deleteMarkOrderIso ThirteenElevenCore.EndpointExclusion.Q04.sourceOrder ThirteenElevenCore.EndpointExclusion.Q04.targetOrder 12 (by decide +kernel)
  have lower := ThirteenShallowEightSeven.ordinary_lower_of_cycle_bank ThirteenElevenCore.EndpointExclusion.Q04.targetOrder
    ThirteenElevenCore.EndpointExclusion.Q04.tips ThirteenElevenCore.EndpointExclusion.Q04.witness ThirteenElevenCore.EndpointExclusion.Q04.valid
    (data.2.2.1.1.of_homotopyEquiv (lowerSetHomeomorph iso).toHomotopyEquiv)
  omega

theorem eleven_canonical_model_target_ordinary_floor {r : Rows} (known : r ∈ models)
    (ord : StrictOrder 13 r) {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 5 ≤ b := by
  obtain inSeven | inResidual := List.mem_append.mp known
  · obtain ⟨other,checked,_,_⟩ := ThirteenElevenCore.FinalRoutes.each_row_realized inSeven
    have equalOrder : other = ord := Subsingleton.elim _ _
    exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
  · simp only [rejected,List.mem_cons,List.not_mem_nil,or_false] at inResidual
    rcases inResidual with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cases00_floor ord actual
    · exact cases01_floor ord actual
    · exact cases02_floor ord actual
    · exact cases03_floor ord actual
    · exact cases04_floor ord actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q05.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q06.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q07.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q08.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q09.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q10.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q11.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q12.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q13.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q14.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q15.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q16.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q17.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q18.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q19.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q20.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q21.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q22.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q23.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q24.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q25.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q26.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q27.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q28.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q29.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q30.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q31.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q32.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q33.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q34.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q35.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q36.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q37.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q38.sourceRows ∈ ThirteenShallowEightLowerTargets.Six.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Six.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q39.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q40.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual
    · have inPrior : ThirteenElevenCore.EndpointExclusion.Q41.sourceRows ∈ ThirteenShallowEightLowerTargets.Five.rows := by decide +kernel
      obtain ⟨other,checked,_⟩ := ThirteenShallowEightLowerTargets.Five.each_row_realized inPrior
      have equalOrder : other = ord := Subsingleton.elim _ _
      exact ordinary_floor_from_existing_profile _ (by decide) (equalOrder ▸ checked) actual

#print axioms ordinary_floor_from_existing_profile
#print axioms nonbeat_mark_of_strict_ordinary_drop
#print axioms eleven_canonical_model_target_ordinary_floor

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
