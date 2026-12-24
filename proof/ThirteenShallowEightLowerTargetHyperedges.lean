module

public import ThirteenShallowEightLowerTargetProofSupport

@[expose] public section

namespace ThirteenShallowEightLowerTargets

open FiniteTopology Topology
open ThirteenShallowEightSeven (CycleWitness CocycleRows rowWeight pathAll pathSum
  unoriented pathSum_congr pathSum_potential cocycle_of_rows ordinary_lower_of_incompatible_peaks)

def hyperedge {P : Type*} [LE P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (tips : List P) (a b : P) : Prop :=
  (a ≤ b ∨ b ≤ a) ∧
  tips.any (fun x => decide (a ≤ x)) = true ∧ tips.any (fun x => decide (b ≤ x)) = true

instance {P : Type*} [LE P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (tips : List P) (a b : P) : Decidable (hyperedge tips a b) := by
  unfold hyperedge
  infer_instance

theorem no_open_of_hypercycle {P : Type*} [PartialOrder P] [Finite P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (c : BinaryOneCocycle P) {tips : List P} {start : P} {path : List P}
    (valid : pathAll (hyperedge tips) start start path)
    (positive : pathSum (unoriented c.weight) start start path = 1)
    {U : Set (WithLowerSet P)} (categorical : IsCategoricalOpen U)
    (contains : ∀ x ∈ tips, WithLowerSet.toLowerSet x ∈ U) :
    False := by
  have low := IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1
  have inU {x : P} (reachable : tips.any (fun t => decide (x ≤ t)) = true) :
      WithLowerSet.toLowerSet x ∈ U := by
    obtain ⟨t,inTips,rel⟩ := List.any_eq_true.mp reachable
    have related : x ≤ t := of_decide_eq_true rel
    exact low (show WithLowerSet.toLowerSet x ≤ WithLowerSet.toLowerSet t from related) (contains t inTips)
  obtain ⟨potential, pairing⟩ := c.exact_on_categoricalOpen categorical
  have every (a b : P) (allowed : hyperedge tips a b) :
      unoriented c.weight a b = potential a + potential b := by
    unfold unoriented
    split
    · rename_i forward
      exact pairing forward (inU allowed.2.1) (inU allowed.2.2)
    · rename_i notForward
      have back := allowed.1.resolve_left notForward
      exact (pairing back (inU allowed.2.2) (inU allowed.2.1)).trans (add_comm _ _)
  rw [pathSum_congr (hyperedge tips) (unoriented c.weight)
     (fun a b => potential a + potential b) every valid, pathSum_potential] at positive
  have zero : ∀ x : ZMod 2, x + x = 0 := by decide +kernel
  exact (by decide +kernel : (0 : ZMod 2) ≠ 1) ((zero (potential start)).symm.trans positive)

def CycleWitness.HyperPath {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (tips : List (Fin n)) (w : CycleWitness n) : Prop :=
  let points : List (CategoryOrder ord) := tips
  pathAll (hyperedge points) w.start w.start w.tail ∧
    pathSum (unoriented (P := CategoryOrder ord) (rowWeight w.weights)) w.start w.start w.tail = 1

instance {n : Nat} {r : Rows} (ord : StrictOrder n r) (tips : List (Fin n)) (w : CycleWitness n) :
    Decidable (CycleWitness.HyperPath ord tips w) := by
  unfold CycleWitness.HyperPath
  dsimp only
  exact @instDecidableAnd _ _
    (ThirteenShallowEightSeven.pathAllDecidable (P := CategoryOrder ord)
      (hyperedge (show List (CategoryOrder ord) from tips)) w.start w.start w.tail)
    (inferInstanceAs (Decidable (_ = (1 : ZMod 2))))

theorem ordinary_lower_of_two_four_cliques {P : Type*} [PartialOrder P]
    (left right : Fin 4 → P) (pivot : P)
    (leftClash : ∀ i j, i ≠ j → ∀ U : Set (WithLowerSet P), IsCategoricalOpen U →
      WithLowerSet.toLowerSet (left i) ∈ U → WithLowerSet.toLowerSet (left j) ∈ U → False)
    (rightClash : ∀ i j, i ≠ j → ∀ U : Set (WithLowerSet P), IsCategoricalOpen U →
      WithLowerSet.toLowerSet (right i) ∈ U → WithLowerSet.toLowerSet (right j) ∈ U → False)
    (tripleClash : ∀ i j, ∀ U : Set (WithLowerSet P), IsCategoricalOpen U →
      WithLowerSet.toLowerSet (left i) ∈ U → WithLowerSet.toLowerSet (right j) ∈ U →
      WithLowerSet.toLowerSet pivot ∈ U → False)
    {d : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) d) : 5 ≤ d := by
  classical
  by_contra! small
  have lower := ordinary_lower_of_incompatible_peaks left leftClash cover
  have exactly : d = 4 := by omega
  subst d
  obtain ⟨opens, categorical, hits⟩ := cover
  choose leftAt leftSeen using fun i => hits (WithLowerSet.toLowerSet (left i))
  choose rightAt rightSeen using fun i => hits (WithLowerSet.toLowerSet (right i))
  have leftSurjective : Function.Surjective leftAt := Finite.surjective_of_injective <| by
    intro i j same
    by_contra different
    exact leftClash i j different _ (categorical (leftAt i)) (leftSeen i) (same.symm ▸ leftSeen j)
  have rightSurjective : Function.Surjective rightAt := Finite.surjective_of_injective <| by
    intro i j same
    by_contra different
    exact rightClash i j different _ (categorical (rightAt i)) (rightSeen i) (same.symm ▸ rightSeen j)
  obtain ⟨chosen,inChosen⟩ := hits (WithLowerSet.toLowerSet pivot)
  obtain ⟨i,hi⟩ := leftSurjective chosen
  obtain ⟨j,hj⟩ := rightSurjective chosen
  exact tripleClash i j _ (categorical chosen) (hi ▸ leftSeen i) (hj ▸ rightSeen j) inChosen

#print axioms no_open_of_hypercycle
#print axioms ordinary_lower_of_two_four_cliques

end ThirteenShallowEightLowerTargets