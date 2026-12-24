module

public import FiniteTopologyLSWeakTwoHighDepthRiseInsertionFold
public import FiniteTopologyLSPrecomputedWeakNonBeatInsertion
public import FiniteTopologyLSCheckedPermutation
public import FiniteTopologyR865ExceptionalTenOldDominator

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkCheck
open Topology HighDepthRiseInsertion
universe u

structure DenialModel where
  width : Nat
  rows : Rows
  denies : ∀ (order : StrictOrder width rows),
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2

def DenialModel.keys (models : List DenialModel) : List (Nat × Rows) :=
  models.map fun entry => (entry.width,entry.rows)

theorem DenialModel.forbids (models : List DenialModel) {n : Nat} {r : Rows}
    (known : (n,r) ∈ DenialModel.keys models) (order : StrictOrder n r) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  obtain ⟨entry,_,same⟩ := List.mem_map.mp known
  have width : entry.width = n := congrArg Prod.fst same
  have rows : entry.rows = r := congrArg Prod.snd same
  subst n
  subst r
  exact entry.denies order

structure Route where
  width : Nat
  source : Rows
  target : Rows
  permutation : List Nat

def Route.keys (routes : List Route) : List (Nat × Rows) :=
  routes.map fun route => (route.width,route.source)

def Route.check (known : List (Nat × Rows)) (route : Route) : Bool :=
  known.contains (route.width,route.target) && orderCheck route.width route.target &&
    checkedPermutation route.width route.source route.target route.permutation

theorem Route.forbids (models : List DenialModel) {routes : List Route}
    (checked : routes.all (Route.check (DenialModel.keys models)) = true)
    {n : Nat} {r : Rows} (known : (n,r) ∈ Route.keys routes)
    (order : StrictOrder n r) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  obtain ⟨entry,present,same⟩ := List.mem_map.mp known
  have width : entry.width = n := congrArg Prod.fst same
  have rows : entry.source = r := congrArg Prod.snd same
  subst n
  subst r
  have verified := List.all_eq_true.mp checked entry present
  simp only [Route.check,Bool.and_eq_true] at verified
  let targetOrder := orderCheck_sound verified.1.2
  obtain ⟨labels⟩ := orderIso_of_checkedPermutation order targetOrder verified.2
  have targetKnown : (entry.width,entry.target) ∈ DenialModel.keys models :=
    List.contains_iff_mem.mp verified.1.1
  intro first
  exact DenialModel.forbids models targetKnown targetOrder
    (first.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr labels.symm 1)))

def markedCutCheck (n : Nat) (known : List (Nat × Rows)) (row : Rows) : Bool :=
  (precomputedWeakNonBeatDescriptors n row).all fun cut =>
    foldCheck n row cut ||
      hasOldDominator n (appendDownUp n row cut) ||
      known.contains (n+1,appendDownUp n row cut)

theorem markedCutCheck_contradicts {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x) (nonBeat : ¬ (UpBeat x ∨ DownBeat x))
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {n : Nat} {row : Rows} (order : StrictOrder n row)
    (labels : CategoryOrder order ≃o {z : P // z ≠ x})
    (models : List DenialModel) {routes : List Route}
    (routesChecked : routes.all (Route.check (DenialModel.keys models)) = true)
    (markedChecked : markedCutCheck n (Route.keys routes) row = true) : False := by
  let pin := encodePinnedDownUp order x labels
  have present := mem_precomputedWeakNonBeatDescriptors_of_mem
    (pin.mem_nonBeatWeakInsertionDescriptors weak nonBeat)
  have verdict := List.all_eq_true.mp markedChecked pin.descriptor present
  rcases Bool.or_eq_true_iff.mp verdict with pose | recorded
  · rcases Bool.or_eq_true_iff.mp pose with fold | old
    · exact fold_check_contradicts_cover_loss pin first missing fold
    · exact Bool.noConfusion ((old_dominator_false pin rigid).symm.trans old)
  · have matching := List.contains_iff_mem.mp
      recorded
    exact Route.forbids models routesChecked matching pin.order
      (first.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr pin.iso 1)))

#print axioms markedCutCheck_contradicts
end FiniteTopology.ThirteenExceptionalTenCoreMarkCheck
