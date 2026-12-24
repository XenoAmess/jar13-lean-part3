module

public import FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

private theorem allNonzeroSuffix_mono {p q : Rows → Bool}
    (implies : ∀ initial, p initial = true → q initial = true)
    (steps : Nat) (base : Rows) (checked : allNonzeroSuffix steps base p = true) :
    allNonzeroSuffix steps base q = true := by
  induction steps generalizing base with
  | zero => exact implies base checked
  | succ steps ih =>
    simp only [allNonzeroSuffix] at checked ⊢
    apply List.all_eq_true.mpr
    intro mask listed
    have selected := List.all_eq_true.mp checked mask listed
    by_cases legal : (mask != 0 && lowerClosed base mask && nonprincipalLower base mask) = true
    · simp only [legal, Bool.not_true, Bool.false_or] at selected ⊢
      exact ih _ selected
    · have outside := Bool.eq_false_iff.mpr legal
      simp only [outside, Bool.not_false, Bool.true_or]

/-- Run the original upper check once, before projecting it into the mixed slices. -/
def wholeMinimaPrefixLeaf (k m b : Nat) (direct : Rows → Bool)
    (bank : RelabelBank) (initial : Rows) : Bool :=
  if canonicalLowerCheck k m initial = true then
    let cache := commonCache initial
    let prepared := prepare k m initial
    scanFilteredLast cache b (upperChoices initial) []
      (prunedMixedLeaf (k+m) (k+m+b) direct bank prepared initial)
  else true

def wholeMinimaPrefixPart (k m b : Nat) (direct : Rows → Bool)
    (representatives : Array Rows) (hints : Array RelabelHint) (mask : Nat) : Bool :=
  let base := List.replicate k 0
  !(mask != 0 && lowerClosed base mask && nonprincipalLower base mask) ||
    allNonzeroSuffix m (base ++ [mask])
      (wholeMinimaPrefixLeaf k (m+1) b direct (bankFromHints representatives hints))

theorem canonicalHintedMixedMinimaPrefixPart_of_whole (k m b : Nat) (direct : Rows → Bool)
    (representatives : Array Rows) (hints : Array RelabelHint)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks) (mask : Nat)
    (checked : wholeMinimaPrefixPart k m b direct representatives hints mask = true) :
    canonicalHintedMixedMinimaPrefixPart k m b direct representatives hints within mask = true := by
  unfold wholeMinimaPrefixPart at checked
  unfold canonicalHintedMixedMinimaPrefixPart
  let base : Rows := List.replicate k 0
  let bank := bankFromHints representatives hints
  change (!(mask != 0 && lowerClosed base mask && nonprincipalLower base mask) ||
    allNonzeroSuffix m (base ++ [mask]) (wholeMinimaPrefixLeaf k (m+1) b direct bank)) = true at checked
  change (!(mask != 0 && lowerClosed base mask && nonprincipalLower base mask) ||
    allNonzeroSuffix m (base ++ [mask]) (canonicalHintedMinimaPrefixLeaf k (m+1) b direct bank within)) = true
  by_cases legal : (mask != 0 && lowerClosed base mask && nonprincipalLower base mask) = true
  · simp only [legal, Bool.not_true, Bool.false_or] at checked ⊢
    apply allNonzeroSuffix_mono _ m (base ++ [mask]) checked
    intro initial accepted
    by_cases selected : mixedSliceFor initial = within
    · simpa only [wholeMinimaPrefixLeaf, canonicalHintedMinimaPrefixLeaf, selected, true_and] using accepted
    · simp [canonicalHintedMinimaPrefixLeaf, selected]
  · have outside := Bool.eq_false_iff.mpr legal
    simp only [outside, Bool.not_false, Bool.true_or]

#print axioms canonicalHintedMixedMinimaPrefixPart_of_whole

end FiniteTopology.SortedLayerCatalogue
