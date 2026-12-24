module
public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport
@[expose] public section
namespace FiniteTopology.SortedLayerCatalogue

/-- Inner check with the final step determined by the original filter recursion. -/
def scanFilteredLast (cache : Array Bool) : Nat → List Nat → Rows → (Rows → Bool) → Bool
  | 0, _, prior, test => test prior.reverse
  | 1, opts, prior, test => opts.all fun s => test (prior.reverse ++ [s])
  | n + 2, opts, prior, test => opts.all fun s =>
      scanFilteredLast cache (n + 1)
        (opts.filter fun t => decide (s ≤ t) && compatible cache s t) (s :: prior) test

theorem scanFilteredLast_eq (cache : Array Bool) (n : Nat) (opts : List Nat)
    (prior : Rows) (test : Rows → Bool) :
    scanFilteredLast cache n opts prior test = scanFiltered cache n opts prior test := by
  induction n generalizing opts prior with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [scanFilteredLast, scanFiltered, List.reverse_cons]
    | succ n =>
      rw [scanFilteredLast.eq_3, scanFiltered.eq_2]
      exact congrArg (List.all opts) (funext fun s => ih _ (s :: prior))

#print axioms scanFilteredLast_eq

end FiniteTopology.SortedLayerCatalogue
