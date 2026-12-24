module

public import FiniteTopologyModernTwelveSevenDeepFibre
public import FiniteTopologyDeepEightElevenSeedForms
public import FiniteTopologyDeepEightOneBeatNormalForm
public import FiniteTopologyBeatDescriptorEnumeration
public import FiniteTopologyLSMarkedBeatInsertion

public section

set_option linter.style.haveILetI false

/-! Finite presentation of the tight two-ordinary-beat branch of the deep-seven fibre. -/
namespace FiniteTopology.MarkedOrder

open Topology DeepEightSeedForms

private theorem seven_seed_checked (r : Nat) (bound : r ≤ 7) :
    orderCheck 10 (rowsForSeed 7 r) = true ∧ shapeForSeed 7 r = true := by
  interval_cases r <;> decide +kernel

/-- If an actual deep ordinary-seven twelve-point source permits two successive ordinary
beat deletions, its checked rows arise from the ten-point extremal seed by two ordinary
beat insertions. The last of these insertions has the designated mark as its dominator. -/
theorem twelve_seven_two_two_beat_rows
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 12)
    {b j : Nat} (actual : HasAtlasProfile M 7 2 b j)
    (y : M.Point) (first : UpBeat y ∨ DownBeat y)
    (z : {x : M.Point // x ≠ y}) (second : UpBeat z ∨ DownBeat z) :
    ∃ r : Nat, 2 ≤ r ∧ r ≤ 7 ∧
      ∃ firstInsertion ∈ beatInsertionDescriptors 10 (rowsForSeed 7 r),
      ∃ secondInsertion : DownUpDescriptor, ∃ mark : Fin 11,
        secondInsertion.IsBeatInsertionWith (appendDownUp 10 (rowsForSeed 7 r) firstInsertion) mark ∧
        ∃ order : StrictOrder 12 (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r)
          firstInsertion) secondInsertion), ∃ iso : CategoryOrder order ≃o M.Point,
          iso mark.castSucc = M.mark ∧ iso (Fin.last 11) = y := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  let Q := {x : M.Point // x ≠ y}
  let R := {x : Q // x ≠ z}
  have countQ : Nat.card Q = 11 := by
    have step : Nat.card Q + 1 = Nat.card M.Point := deleteNatCard_add_one y
    omega
  have countR : Nat.card R = 10 := by
    have step : Nat.card R + 1 = Nat.card Q := deleteNatCard_add_one z
    omega
  have nonbeat := actual.mark_nonbeat M
  have away : M.mark ≠ y := fun same => nonbeat (same.symm ▸ first)
  have oldDominator : BeatDominatedBy y M.mark := by
    have existsDominator : ∃ d, BeatDominatedBy y d := by
      rcases first with ⟨d, less, least⟩ | ⟨d, less, greatest⟩
      · exact ⟨d, Or.inl ⟨less, least⟩⟩
      · exact ⟨d, Or.inr ⟨less, greatest⟩⟩
    obtain ⟨d, dominated⟩ := existsDominator
    exact twelve_seven_two_beat_dominated_by_mark M size actual dominated ▸ dominated
  obtain ⟨_, _, connected, endpoints⟩ := actual
  obtain ⟨_, source, _⟩ := endpoints.holds
  have profileQ : OrderCategoryDepthAt Q 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion first).mp source
  have profileR : OrderCategoryDepthAt R 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion second).mp profileQ
  have connectedQ : orderComponentCount Q = 1 := (orderComponentCount_beatFold first).symm.trans connected
  have connectedR : orderComponentCount R = 1 := (orderComponentCount_beatFold second).symm.trans connectedQ
  have noBeatR : NoBeat R := by
    by_contra notCore
    simp only [NoBeat, not_forall, not_and_or, not_not] at notCore
    obtain ⟨z', next⟩ := notCore
    let U := {x : R // x ≠ z'}
    have profileU : OrderCategoryDepthAt U 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion next).mp profileR
    have connectedU : orderComponentCount U = 1 := (orderComponentCount_beatFold next).symm.trans connectedR
    obtain ⟨_, _, _, _, _, low, high, _⟩ :=
      deep_ordinary_beat_core_at_least_add_three (by decide) (by decide) connectedU profileU
    have countU : Nat.card U + 1 = Nat.card R := deleteNatCard_add_one z'
    rw [Nat.card_eq_fintype_card (α := U)] at countU
    omega
  letI : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty R := inferInstance
  letI : Nonempty R := ⟨base⟩
  have notIsolated := nontrivial_connected_no_isolated base
    ((orderComponentCount_eq_one_iff_connected base).mp connectedR)
  have cardR : Fintype.card R = 10 := Nat.card_eq_fintype_card.symm.trans countR
  obtain ⟨r, low, high, ⟨geometry⟩⟩ := deep_ordinary_add_three_is_extremal
    R noBeatR notIsolated (by decide) profileR.1 cardR (firstCoverDenied_of_stable_depth_two profileR)
  obtain ⟨goodOrder, shape⟩ := seven_seed_checked r high
  let seed := orderCheck_sound goodOrder
  let seedLabels : CategoryOrder seed ≃o R := (seedOrderIso seed shape).symm.trans geometry.symm
  let restoreZ := encodePinnedDownUp seed z seedLabels
  let restoreY := encodePinnedDownUp restoreZ.order y restoreZ.iso
  let mark := restoreZ.iso.symm ⟨M.mark, away⟩
  have fixed : restoreZ.iso mark = ⟨M.mark, away⟩ := restoreZ.iso.apply_symm_apply _
  have dominator : restoreY.descriptor.IsBeatInsertionWith
      (appendDownUp 10 (rowsForSeed 7 r) restoreZ.descriptor) mark := by
    apply (restoreY.beatWitness_iff mark).mp
    rw [fixed]
    exact oldDominator
  exact ⟨r, low, high, restoreZ.descriptor, restoreZ.mem_beatInsertionDescriptors second,
    restoreY.descriptor, mark, dominator, restoreY.order, restoreY.iso,
    (restoreY.old mark).trans (congrArg Subtype.val fixed), restoreY.last⟩

#print axioms twelve_seven_two_two_beat_rows

end FiniteTopology.MarkedOrder