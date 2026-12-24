module

public import FiniteTopologyDeepEightTwoBeatBranchAudit

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightPositive DeepEightSeedForms

def HasDeepEightRepresentative (marked : MarkedOrder.{0}) : Prop :=
  ∃ rows ∈ [Case40.rows, Case44.rows, Case54.rows], ∃ order : StrictOrder 13 rows,
    ∃ e : marked.Point ≃o CategoryOrder order, e marked.mark = (12 : Fin 13)

/-- The exact positive roster realizes the endpoint under arbitrary marked
order isomorphisms. -/
theorem HasDeepEightRepresentative.realizes
    {marked : MarkedOrder.{0}} [Finite marked.Point] (h : HasDeepEightRepresentative marked) :
    HasAtlasProfile marked 8 2 8 1 := by
  obtain ⟨r, present, order, e, pin⟩ := h
  have origin : HasAtlasProfile (ofRows order 12) 8 2 8 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with eq | eq | eq
    · subst r
      exact Case40.markedRealization order
    · subst r
      exact Case44.markedRealization order
    · subst r
      exact Case54.markedRealization order
  have back : e.symm (12 : Fin 13) = marked.mark :=
    e.injective ((e.apply_symm_apply _).trans pin.symm)
  exact HasAtlasProfile.of_orderIso (M := ofRows order 12) (N := marked) e.symm back origin

/-- Auditable finite inputs sufficient for mathematical completeness.
The two-beat data are independent for each of the four eleven-point seeds. -/
structure DeepEightBranchAudits where
  noBeat : ∀ {r}, r ∈ WeakDeletionAddFiveLayout.validLayouts 8 →
    ∀ (order : StrictOrder 13 r) (mark : Fin 13), HasAtlasProfile (ofRows order mark) 8 2 8 1 →
      HasDeepEightRepresentative (ofRows order mark)
  oneBeat : ∀ {base d}, base ∈ WeakDeletionAddFiveCoreLayout.validLayouts 8 →
    d ∈ beatInsertionDescriptors 12 base →
    ∀ (order : StrictOrder 13 (appendDownUp 12 base d)) (mark : Fin 13), HasAtlasProfile (ofRows order mark) 8 2 8 1 →
      HasDeepEightRepresentative (ofRows order mark)
  twoBeats : ∀ r : Nat, 5 ≤ r → r ≤ 8 → TwoBeatBranchAudit (rowsForSeed 8 r)

/-- Complete branch audits give the equivalence for an arbitrary marked
thirteen-point order, independently of its presentation. -/
theorem DeepEightBranchAudits.classifies (audit : DeepEightBranchAudits)
    (marked : MarkedOrder.{0}) [Finite marked.Point] (size : Nat.card marked.Point = 13) :
    HasAtlasProfile marked 8 2 8 1 ↔ HasDeepEightRepresentative marked := by
  refine ⟨fun h => ?_, HasDeepEightRepresentative.realizes⟩
  obtain ⟨r, family, order, mark, labels, pinned⟩ := arbitrary_marked_deep_eight_normal_form marked size h
  let _ : Finite (ofRows order mark).Point := inferInstanceAs (Finite (Fin 13))
  have markEq : labels.symm marked.mark = (show CategoryOrder order from mark) :=
    labels.injective ((labels.apply_symm_apply _).trans pinned.symm)
  have profile := HasAtlasProfile.of_orderIso (M := marked) (N := ofRows order mark) labels.symm markEq h
  have represented : HasDeepEightRepresentative (ofRows order mark) := by
    cases family with
    | noBeat listed => exact audit.noBeat listed order mark profile
    | oneBeat listed beat => exact audit.oneBeat listed beat order mark profile
    | twoBeats lower upper first second =>
      exact (audit.twoBeats _ lower upper).covers first second order mark profile
  obtain ⟨rows, present, target, e, matchMark⟩ := represented
  exact ⟨rows, present, target, labels.symm.trans e, (congrArg e markEq).trans matchMark⟩

#print axioms HasDeepEightRepresentative.realizes
#print axioms DeepEightBranchAudits.classifies

end FiniteTopology.DeepEightCatalogue
