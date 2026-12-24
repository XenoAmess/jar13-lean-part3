module

public import FiniteTopologyDeepEightFastInsertionAudit
public import FiniteTopologyDeepEightOldDominatorBranches

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightPositive DeepEightScreen

structure PrincipalInsertionGroup where
  source : FastLastInsertionGroup
  lowerBlocked : Option OldDominator
  upperBlocked : Option OldDominator

def PrincipalInsertionGroup.checkLower (group : PrincipalInsertionGroup) : Bool :=
  let r := group.source.original.base
  match group.lowerBlocked with
  | some claim => claim.blocksPrincipalLower r 11
  | none =>
    let old := group.source.old.filter (fun w => w.holds r 11)
    (principalLowerDescriptors r 11).all (group.source.checkCandidate old)

def PrincipalInsertionGroup.checkUpper (group : PrincipalInsertionGroup) : Bool :=
  let r := group.source.original.base
  match group.upperBlocked with
  | some claim => claim.blocksPrincipalUpper r 11
  | none =>
    let old := group.source.old.filter (fun w => w.holds r 11)
    (principalUpperDescriptors r 11).all (group.source.checkCandidate old)

def PrincipalInsertionGroup.check (group : PrincipalInsertionGroup) : Bool :=
  group.checkLower && group.checkUpper

/-- A checked branch certificate can discharge every opposite submask at
once. Only branches with no such certificate require list evaluation. -/
theorem PrincipalInsertionGroup.classifies {group : PrincipalInsertionGroup}
    (checked : group.check = true) {d : DownUpDescriptor}
    (listed : d ∈ beatInsertionDescriptorsAt 12 group.source.original.base 11)
    (origin : StrictOrder 13 (appendDownUp 12 group.source.original.base d))
    (profile : HasAtlasProfile (ofRows origin 11) 8 2 8 1) :
    ∃ rows ∈ [Case40.rows, Case44.rows, Case54.rows], ∃ order : StrictOrder 13 rows,
      ∃ e : CategoryOrder origin ≃o CategoryOrder order, e (11 : Fin 13) = (12 : Fin 13) := by
  obtain ⟨checkLower, checkUpper⟩ := Bool.and_eq_true_iff.mp checked
  rcases at_mark_in_a_principal_branch listed with lower | upper
  · unfold PrincipalInsertionGroup.checkLower at checkLower
    split at checkLower
    next claim _ => exact (claim.exclude_principalLower checkLower lower origin profile).elim
    next =>
      exact FastLastInsertionGroup.classifiesCheckedCandidate (List.all_eq_true.mp checkLower d lower) origin profile
  · unfold PrincipalInsertionGroup.checkUpper at checkUpper
    split at checkUpper
    next claim _ => exact (claim.exclude_principalUpper checkUpper upper origin profile).elim
    next =>
      exact FastLastInsertionGroup.classifiesCheckedCandidate (List.all_eq_true.mp checkUpper d upper) origin profile

#print axioms PrincipalInsertionGroup.classifies

end FiniteTopology.DeepEightCatalogue
