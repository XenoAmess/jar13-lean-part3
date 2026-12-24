module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMarkedScreen

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen DeepEightPositive WeakDeletionMaskedBeat

/-- Only insertions passing the necessary marked screen need a
representative index and a permutation witness. -/
structure LastInsertionMatch where
  below : Nat
  above : Nat
  index : Nat
  relabel : MarkedRelabel 13

def checkLastInsertion (base : Rows) (bad : List KnownDominator)
    (witnesses : List LastInsertionMatch) (d : DownUpDescriptor) : Bool :=
  let source := appendDownUp 12 base d
  match witnesses.find? (fun m => m.below == d.below && m.above == d.above) with
  | none => bad.any (KnownDominator.check source 11) ||
      !maskedWeak (upperMasks 13 source) (lowerMasks 13 source) (11 : Fin 13)
  | some hit =>
    match checkedCases[hit.index]? with
    | none => false
    | some entry => decide (hit.relabel.correct source entry.rows 11 12)

structure LastInsertionGroup where
  base : Rows
  bad : List KnownDominator
  witnesses : List LastInsertionMatch

def LastInsertionGroup.check (group : LastInsertionGroup) : Bool :=
  (beatInsertionDescriptorsAt 12 group.base 11).all (checkLastInsertion group.base group.bad group.witnesses)

/-- A verified final insertion audit classifies every actual realization
extending the fixed twelve-point marked presentation. -/
theorem checked_last_insertions_classified {group : LastInsertionGroup}
    (checked : group.check = true)
    {d : DownUpDescriptor} (listed : d ∈ beatInsertionDescriptorsAt 12 group.base 11)
    (origin : StrictOrder 13 (appendDownUp 12 group.base d)) (profile : HasAtlasProfile (ofRows origin 11) 8 2 8 1) :
    ∃ rows ∈ [Case40.rows, Case44.rows, Case54.rows], ∃ order : StrictOrder 13 rows,
      ∃ e : CategoryOrder origin ≃o CategoryOrder order, e (11 : Fin 13) = (12 : Fin 13) := by
  have tested := List.all_eq_true.mp checked d listed
  unfold checkLastInsertion at tested
  split at tested
  next =>
    have necessary := masked_weak_necessary origin 11 profile
    rcases Bool.or_eq_true_iff.mp tested with emits | impossible
    · obtain ⟨data, _, wrong⟩ := List.any_eq_true.mp emits
      exact (data.rejects origin 11 wrong profile).elim
    · simp [necessary] at impossible
  next hit _ =>
    split at tested
    next => simp at tested
    next entry member =>
      obtain ⟨target, label, pin⟩ := MarkedRelabel.correct_sound (of_decide_eq_true tested) origin
      let _ : Finite (ofRows target 12).Point := inferInstanceAs (Finite (Fin 13))
      have transported := HasAtlasProfile.of_orderIso (M := ofRows origin 11) (N := ofRows target 12) label pin profile
      have positive : entry.rows ∈ (checkedCases.filter CheckedCase.realized).map CheckedCase.rows :=
        List.mem_map.mpr ⟨entry, List.mem_filter.mpr
          ⟨List.mem_of_getElem? member, (profile_iff_flag entry target).mp transported⟩, rfl⟩
      rw [exactly_three_positive_rows] at positive
      exact ⟨entry.rows, positive, target, label, pin⟩

#print axioms checked_last_insertions_classified

end FiniteTopology.DeepEightCatalogue
