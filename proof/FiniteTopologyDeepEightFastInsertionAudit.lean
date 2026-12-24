module

public import FiniteTopologyDeepEightInsertionAudit
public import FiniteTopologyDeepEightOldDominatorGate
public import FiniteTopologyDeepEightIsolatedLink

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen DeepEightPositive WeakDeletionMaskedBeat

/-- Data for early rejection before rebuilding an endpoint's two full
strict-neighborhood masks. -/
structure FastLastInsertionGroup where
  original : LastInsertionGroup
  old : List OldDominator
  isolateUpper : List (Fin 13 × Fin 13)
  isolateLower : List (Fin 13 × Fin 13)

def checkedNeighborhood (base : Rows) (d : DownUpDescriptor) (live : Nat)
    (isolates : List (Fin 13 × Fin 13)) : Bool :=
  if isolates.any (fun e => isolatedPairCheck (appendDownUp 12 base d) live e.1 e.2) then false
  else maskedGreedy (Vector.ofFn (appendedUpperMask 12 base d))
    (Vector.ofFn (appendedLowerMask 12 base d)) 13 live

private theorem checkedNeighborhood_eq {base : Rows} {d : DownUpDescriptor} (live : Nat)
    (order : StrictOrder 13 (appendDownUp 12 base d)) (isolates : List (Fin 13 × Fin 13)) :
    checkedNeighborhood base d live isolates =
      maskedGreedy (upperMasks 13 (appendDownUp 12 base d)) (lowerMasks 13 (appendDownUp 12 base d)) 13 live := by
  unfold checkedNeighborhood
  split
  next yes =>
    obtain ⟨⟨p, q⟩, _, certified⟩ := List.any_eq_true.mp yes
    exact (isolated_pair_blocks_masked_contraction order live p q certified).symm
  next =>
    have upper : Vector.ofFn (appendedUpperMask 12 base d) = upperMasks 13 (appendDownUp 12 base d) :=
      congrArg (fun f : Fin 13 → Nat => Vector.ofFn f) (funext (appendedUpperMask_eq base d))
    have lower : Vector.ofFn (appendedLowerMask 12 base d) = lowerMasks 13 (appendDownUp 12 base d) :=
      congrArg (fun f : Fin 13 → Nat => Vector.ofFn f) (funext (appendedLowerMask_eq base d))
    rw [upper, lower]

def FastLastInsertionGroup.fastReject (group : FastLastInsertionGroup) (d : DownUpDescriptor) : Bool :=
    !((checkedNeighborhood group.original.base d (appendedUpperMask 12 group.original.base d 11)
        group.isolateUpper) ||
      (checkedNeighborhood group.original.base d (appendedLowerMask 12 group.original.base d 11)
        group.isolateLower))

theorem FastLastInsertionGroup.fastReject_sound {group : FastLastInsertionGroup} {d : DownUpDescriptor}
    (order : StrictOrder 13 (appendDownUp 12 group.original.base d))
    (rejected : group.fastReject d = true) :
    ¬ HasAtlasProfile (ofRows order 11) 8 2 8 1 := by
  intro profile
  have weak := masked_weak_necessary order 11 profile
  unfold FastLastInsertionGroup.fastReject at rejected
  rw [checkedNeighborhood_eq _ order, checkedNeighborhood_eq _ order,
    appendedUpperMask_eq, appendedLowerMask_eq] at rejected
  change (!(maskedWeak (upperMasks 13 (appendDownUp 12 group.original.base d))
    (lowerMasks 13 (appendDownUp 12 group.original.base d)) (11 : Fin 13))) = true at rejected
  rw [weak] at rejected
  contradiction

def FastLastInsertionGroup.checkCandidate (group : FastLastInsertionGroup) (old : List OldDominator)
    (d : DownUpDescriptor) : Bool :=
  old.any (fun w => w.survives d) || group.fastReject d ||
    checkLastInsertion group.original.base group.original.bad group.original.witnesses d

def FastLastInsertionGroup.check (group : FastLastInsertionGroup) : Bool :=
  let old := group.old.filter (fun w => w.holds group.original.base 11)
  (beatInsertionDescriptorsAt 12 group.original.base 11).all (group.checkCandidate old)

theorem FastLastInsertionGroup.classifiesCheckedCandidate {group : FastLastInsertionGroup}
    {d : DownUpDescriptor}
    (tested : group.checkCandidate (group.old.filter (fun w => w.holds group.original.base 11)) d = true)
    (origin : StrictOrder 13 (appendDownUp 12 group.original.base d))
    (profile : HasAtlasProfile (ofRows origin 11) 8 2 8 1) :
    ∃ rows ∈ [Case40.rows, Case44.rows, Case54.rows], ∃ order : StrictOrder 13 rows,
      ∃ e : CategoryOrder origin ≃o CategoryOrder order, e (11 : Fin 13) = (12 : Fin 13) := by
  rcases Bool.or_eq_true_iff.mp tested with earlier | usual
  · rcases Bool.or_eq_true_iff.mp earlier with old | weak
    · obtain ⟨witness, inOld, notRemoved⟩ := List.any_eq_true.mp old
      have already := (List.mem_filter.mp inOld).2
      exact (witness.rejects already notRemoved origin profile).elim
    · exact (FastLastInsertionGroup.fastReject_sound origin weak profile).elim
  unfold checkLastInsertion at usual
  split at usual
  next =>
    rcases Bool.or_eq_true_iff.mp usual with emits | hidden
    · obtain ⟨data, _, wrong⟩ := List.any_eq_true.mp emits
      exact (data.rejects origin 11 wrong profile).elim
    · simp [masked_weak_necessary origin 11 profile] at hidden
  next hit _ =>
    split at usual
    next => simp at usual
    next entry member =>
      obtain ⟨target, label, pin⟩ := MarkedRelabel.correct_sound (of_decide_eq_true usual) origin
      let _ : Finite (ofRows target 12).Point := inferInstanceAs (Finite (Fin 13))
      have transported := HasAtlasProfile.of_orderIso (M := ofRows origin 11) (N := ofRows target 12) label pin profile
      have positive : entry.rows ∈ (checkedCases.filter CheckedCase.realized).map CheckedCase.rows :=
        List.mem_map.mpr ⟨entry, List.mem_filter.mpr
          ⟨List.mem_of_getElem? member, (profile_iff_flag entry target).mp transported⟩, rfl⟩
      rw [exactly_three_positive_rows] at positive
      exact ⟨entry.rows, positive, target, label, pin⟩

theorem FastLastInsertionGroup.classifies {group : FastLastInsertionGroup}
    (checked : group.check = true) {d : DownUpDescriptor}
    (listed : d ∈ beatInsertionDescriptorsAt 12 group.original.base 11)
    (origin : StrictOrder 13 (appendDownUp 12 group.original.base d))
    (profile : HasAtlasProfile (ofRows origin 11) 8 2 8 1) :
    ∃ rows ∈ [Case40.rows, Case44.rows, Case54.rows], ∃ order : StrictOrder 13 rows,
      ∃ e : CategoryOrder origin ≃o CategoryOrder order, e (11 : Fin 13) = (12 : Fin 13) :=
  FastLastInsertionGroup.classifiesCheckedCandidate (List.all_eq_true.mp checked d listed) origin profile

#print axioms FastLastInsertionGroup.fastReject_sound
#print axioms FastLastInsertionGroup.classifies

end FiniteTopology.DeepEightCatalogue
