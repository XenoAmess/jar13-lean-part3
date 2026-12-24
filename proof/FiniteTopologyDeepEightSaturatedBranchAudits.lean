module

public import FiniteTopologyDeepEightSaturatedNormalForm
public import FiniteTopologyDeepEightPrincipalTwoBeatAudit

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen DeepEightSeedForms

/-- The larger-core sectors can be audited with their saturated ordinary
cores and the restricted insertion at the actual mark. -/
structure SaturatedDeepEightBranchAudits where
  noBeat : ∀ {r}, r ∈ WeakDeletionAddFiveLayout.validLayouts 8 →
    ∀ (order : StrictOrder 13 r), SaturatedRowsCore order → ∀ mark : Fin 13,
      ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1
  oneBeat : ∀ {base}, base ∈ WeakDeletionAddFiveCoreLayout.validLayouts 8 →
    ∀ (w : Fin 12) {d}, d ∈ beatInsertionDescriptorsAt 12 base w →
    ∀ (order : StrictOrder 13 (appendDownUp 12 base d)), SaturatedRowsCore (preInsertionOrder order) →
      ¬ HasAtlasProfile (ofRows order w.castSucc) 8 2 8 1
  twoBeats : ∀ r : Nat, 5 ≤ r → r ≤ 8 → CoversMarkedTwoBeatSeed (rowsForSeed 8 r)

theorem SaturatedDeepEightBranchAudits.classifies (audit : SaturatedDeepEightBranchAudits)
    (marked : MarkedOrder.{0}) [Finite marked.Point] (size : Nat.card marked.Point = 13) :
    HasAtlasProfile marked 8 2 8 1 ↔ HasDeepEightRepresentative marked := by
  refine ⟨fun h => ?_, HasDeepEightRepresentative.realizes⟩
  obtain ⟨rows, order, family, mark, labels, pinned⟩ :=
    arbitrary_marked_deep_eight_saturated_normal_form marked size h
  let _ : Finite (ofRows order mark).Point := inferInstanceAs (Finite (Fin 13))
  have pinBack : labels.symm marked.mark = (show CategoryOrder order from mark) :=
    labels.injective ((labels.apply_symm_apply _).trans pinned.symm)
  have profile := HasAtlasProfile.of_orderIso (M := marked) (N := ofRows order mark) labels.symm pinBack h
  cases family with
  | noBeat listed core => exact (audit.noBeat listed order core mark profile).elim
  | oneBeat listed beat core =>
    obtain ⟨w, equal, atW⟩ := deep_eight_last_insertion_at_mark marked size h (by assumption) labels pinned beat
    subst mark
    exact (audit.oneBeat listed w atW (by assumption) core profile).elim
  | twoBeats lower upper first second =>
    obtain ⟨target, positive, targetOrder, e, matched⟩ :=
      audit.twoBeats _ lower upper first second (by assumption) mark profile
    exact ⟨target, positive, targetOrder, labels.symm.trans e, (congrArg e pinBack).trans matched⟩

#print axioms SaturatedDeepEightBranchAudits.classifies

end FiniteTopology.DeepEightCatalogue
