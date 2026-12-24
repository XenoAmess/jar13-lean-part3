module

public import FiniteTopologyTwelveSixFourPairTemplateCut

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open WeakDeletionLevelLayouts R490FloorChecks.CoverGate

/-- Every chosen prefix has already been offered as a cut, so there is no need
to retry pairs of earlier columns when the next column is added. -/
def newestTipPair (base : Rows) (seen : List Nat) : Bool :=
  match seen.getLast? with
  | none => false
  | some last => seen.dropLast.any (fun earlier => pairTemplateCheck base earlier last)

private theorem findsPairTemplate_snoc (base : Rows) (seen : List Nat) (last : Nat) :
    findsPairTemplate base (seen ++ [last]) =
      (findsPairTemplate base seen || seen.any (fun earlier => pairTemplateCheck base earlier last)) := by
  induction seen with
  | nil => rfl
  | cons x more ih =>
    simp only [List.cons_append, findsPairTemplate, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, ih]
    ac_rfl

theorem findsPairTemplate_of_newest (base : Rows) (seen : List Nat)
    (checked : newestTipPair base seen = true) :
    findsPairTemplate base seen = true := by
  by_cases empty : seen = []
  · subst seen
    simp [newestTipPair] at checked
  · rw [newestTipPair, List.getLast?_eq_some_getLast empty] at checked
    change seen.dropLast.any (fun earlier => pairTemplateCheck base earlier (seen.getLast empty)) = true at checked
    have closed := List.dropLast_concat_getLast empty
    conv_lhs => rw [← closed]
    rw [findsPairTemplate_snoc, checked, Bool.or_true]

def sixTipCoveredPrefixNewest (m : Nat) (buckets : Array (List SourceAddress)) (base : Rows) : Bool :=
  let choices := (nextMasks base).map fun column => (column, immediatePredecessors base column)
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  coverTopsWithCut base.length choices 6 state (newestTipPair base) (sixTipTailCheck m buckets base)

theorem sixTipCoveredPrefixNewest_eq (m : Nat) (buckets : Array (List SourceAddress)) (base : Rows) :
    sixTipCoveredPrefixNewest m buckets base = sixTipCoveredPrefix m buckets base := by
  rw [sixTipCoveredPrefix_eq]
  apply coverTopsWithCut_eq
  intro seen rest earlier
  simp only [sixTipTailCheck, findsPairTemplate_append seen rest (findsPairTemplate_of_newest base seen earlier),
    Bool.true_or]

#print axioms findsPairTemplate_of_newest
#print axioms sixTipCoveredPrefixNewest_eq

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
