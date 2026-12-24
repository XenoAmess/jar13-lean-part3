module

public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightBranchAudits

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightPositive

/-- The exact marked completeness statement for one eleven-point seed. -/
def CoversMarkedTwoBeatSeed (seed : Rows) : Prop :=
  ∀ {first last : DownUpDescriptor}, first ∈ beatInsertionDescriptors 11 seed →
    last ∈ beatInsertionDescriptors 12 (appendDownUp 11 seed first) →
    ∀ (order : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 seed first) last)) (mark : Fin 13),
      HasAtlasProfile (ofRows order mark) 8 2 8 1 → HasDeepEightRepresentative (ofRows order mark)

theorem TwoBeatBranchAudit.covers_seed {seed : Rows} (audit : TwoBeatBranchAudit seed) :
    CoversMarkedTwoBeatSeed seed :=
  fun a b order mark profile => audit.covers a b order mark profile

/-- The finite audit can store whole-branch exclusions or bounded
enumerations, while reusing the checked first-step relabelings. -/
structure PrincipalTwoBeatAudit (seed : Rows) where
  normalized : Array Rows
  first : List IntermediateInput
  firstDescriptors : first.map IntermediateInput.descriptor = beatInsertionDescriptors 11 seed
  checkedFirst : first.all (IntermediateInput.check seed normalized) = true
  last : List { group : PrincipalInsertionGroup // group.check = true }
  lastRows : last.map (fun group => group.val.source.original.base) = normalized.toList

theorem PrincipalTwoBeatAudit.covers {seed : Rows} (audit : PrincipalTwoBeatAudit seed) :
    CoversMarkedTwoBeatSeed seed := by
  intro first last firstAllowed lastAllowed origin mark profile
  let _ : Finite (ofRows origin mark).Point := inferInstanceAs (Finite (Fin 13))
  have size : Nat.card (ofRows origin mark).Point = 13 := Nat.card_fin _
  obtain ⟨w, actualMark, atW⟩ := deep_eight_last_insertion_at_mark (ofRows origin mark) size profile
    origin (OrderIso.refl _) rfl lastAllowed
  subst mark
  rw [← audit.firstDescriptors] at firstAllowed
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp firstAllowed
  obtain ⟨_, middle, located, checkedMiddle, rename, pinned⟩ :=
    IntermediateInput.check_sound (List.all_eq_true.mp audit.checkedFirst entry present) (preInsertionOrder origin) w
  obtain ⟨d, admitted, newOrder, recoded, markEq⟩ :=
    relabel_marked_intermediate_reinserts origin atW checkedMiddle rename pinned
  have listedMiddle : middle ∈ audit.last.map (fun group => group.val.source.original.base) := by
    rw [audit.lastRows]
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? located)
  obtain ⟨⟨⟨⟨⟨_, _, _⟩, _, _, _⟩, _, _⟩, certified⟩, _, rfl⟩ := List.mem_map.mp listedMiddle
  let _ : Finite (ofRows newOrder 11).Point := inferInstanceAs (Finite (Fin 13))
  have marked : recoded.symm w.castSucc = (11 : Fin 13) :=
    recoded.injective ((recoded.apply_symm_apply _).trans markEq.symm)
  have carried := HasAtlasProfile.of_orderIso (M := ofRows origin w.castSucc) (N := ofRows newOrder 11)
    recoded.symm marked profile
  obtain ⟨rows, positive, target, label, labelMark⟩ :=
    PrincipalInsertionGroup.classifies certified admitted newOrder carried
  exact ⟨rows, positive, target, recoded.symm.trans label, (congrArg label marked).trans labelMark⟩

#print axioms TwoBeatBranchAudit.covers_seed
#print axioms PrincipalTwoBeatAudit.covers

end FiniteTopology.DeepEightCatalogue
