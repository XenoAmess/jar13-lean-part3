module

public import FiniteTopologyDeepSixSplitRetractions
public import FiniteTopologyLSWeakDeletionSubdivisionMonotonicity
import all FiniteTopologyLSWeakDeletionSubdivisionMonotonicity
import all FiniteTopologyLSDiscreteMaxima
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 2400000
set_option maxRecDepth 47000

namespace FiniteTopology.MarkedOrder.DeepSixShared
open R139TwoBeat Topology ContinuousMap
open private DiscreteMaxima.categorical_contains_at_most_one_apex from FiniteTopologyLSDiscreteMaxima

abbrev Square := DiscreteMaxima (CategoryOrder twoBase) 2
def squareLabels : Square ≃ Fin 4 := finSumFinEquiv

instance : Fintype Square := inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))

instance (x y : Square) : Decidable (x ≤ y) := by
  change Sum (CategoryOrder twoBase) (Fin 2) at x y
  cases x <;> cases y
  · rename_i a b
    letI : Decidable (a = b) :=
      inferInstanceAs (Decidable ((show Fin 2 from a) = (show Fin 2 from b)))
    exact decidable_of_iff (a = b) ((DiscreteMaxima.base_le_base _ _).trans (twoBase_discrete _ _)).symm
  · exact isTrue (DiscreteMaxima.base_le_apex _ _)
  · exact isFalse (DiscreteMaxima.not_apex_le_base _ _)
  · exact decidable_of_iff (_ = _) (DiscreteMaxima.apex_le_apex _ _).symm

structure SquareWitness where
  inc : Fin 4 → Fin 11
  proj : Fin 11 → Fin 4

def SquareWitness.Valid (w : SquareWitness) (rows : Rows) (x a b : Fin 11) : Prop :=
  (∀ i j : Square, i ≤ j →
    localLe rows (w.inc (squareLabels i)) (w.inc (squareLabels j))) ∧
  (∀ i j : Fin 11, localLe rows i j →
    squareLabels.symm (w.proj i) ≤ squareLabels.symm (w.proj j)) ∧
  (∀ i : Fin 4, w.proj (w.inc i) = i) ∧ (∀ i : Fin 4, w.inc i ≠ x) ∧
  w.inc (squareLabels (DiscreteMaxima.apex 0)) = a ∧
  w.inc (squareLabels (DiscreteMaxima.apex 1)) = b

instance (w : SquareWitness) (rows : Rows) (x a b : Fin 11) : Decidable (w.Valid rows x a b) := by
  unfold SquareWitness.Valid
  infer_instance

private theorem pull_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} (categorical : IsCategoricalOpen U) (incl : C(Y, X)) (fold : C(X, Y))
    (split : fold.comp incl = ContinuousMap.id Y) :
    IsCategoricalOpen (incl ⁻¹' U) := by
  obtain ⟨isOpenUi, point, deform⟩ := categorical
  let V := incl ⁻¹' U
  let insertion : C(V, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let restrict : C(V, U) := ⟨fun y => ⟨incl y.val, y.property⟩,
    (incl.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have homotopy := ((Homotopic.refl restrict).hcomp deform).hcomp (Homotopic.refl fold)
  change (fold.comp (incl.comp insertion)).Homotopic (ContinuousMap.const V (fold point))
    at homotopy
  rw [← ContinuousMap.comp_assoc, split, ContinuousMap.id_comp] at homotopy
  exact ⟨isOpenUi.preimage incl.continuous, fold point, homotopy⟩

def PairwiseSquares (rows : Rows) (x : Fin 11) (tops : Fin 4 → Fin 11)
    (certs : List SquareWitness) : Prop :=
  (∀ i, tops i ≠ x) ∧
    ∀ i j : Fin 4, i < j → ∃ w ∈ certs, w.Valid rows x (tops i) (tops j)

instance (rows : Rows) (x : Fin 11) (tops : Fin 4 → Fin 11) (certs : List SquareWitness) :
    Decidable (PairwiseSquares rows x tops certs) := by
  unfold PairwiseSquares
  infer_instance

theorem survivor_of_pairwise_squares {rows : Rows} {x : Fin 11} {tops : Fin 4 → Fin 11}
    {certs : List SquareWitness} (checked : PairwiseSquares rows x tops certs) :
    SurvivorBound rows x := by
  classical
  intro P _ _ _ core path ord labels b after
  obtain ⟨⟨retract,fixes⟩,_⟩ := FiniteTopology.BeatDeletionPath.orderRetraction_and_lowerHomotopy path
  let full : P →o (Finset.univ : Finset P) :=
    ⟨fun p => ⟨p,Finset.mem_univ p⟩, fun _ _ le => le⟩
  let survivor := {v : P // v ≠ (labels x).val}
  let point (i : Fin 4) : survivor :=
    ⟨(labels (tops i)).val, fun h => checked.1 i (labels.injective (Subtype.ext h))⟩
  obtain ⟨U,categorical,covers⟩ := after
  choose colour hit using fun i : Fin 4 => covers (WithLowerSet.toLowerSet (point i))
  have separate {i j : Fin 4} (ij : i < j) (same : colour i = colour j) : False := by
    obtain ⟨w,_,incOrd,projOrd,fixed,away,left,right⟩ := checked.2 i j ij
    let embed : Square →o survivor :=
      ⟨fun p => ⟨(labels (w.inc (squareLabels p))).val,
        fun eq => away (squareLabels p) (labels.injective (Subtype.ext eq))⟩,
        fun a b h => labels.monotone (incOrd a b h)⟩
    let project : survivor →o Square :=
      ⟨fun p => squareLabels.symm (w.proj (labels.symm (retract (full p.val)))),
        fun a b h => projOrd _ _ (labels.symm.monotone (retract.monotone (full.monotone h)))⟩
    have back : Function.LeftInverse project embed := by
      intro p
      let old := labels (w.inc (squareLabels p))
      have keep : retract (full (embed p).val) = old :=
        Subtype.ext (fixes (full (embed p).val) old.property)
      change squareLabels.symm (w.proj (labels.symm (retract (full (embed p).val)))) = p
      rw [keep]
      change squareLabels.symm (w.proj (labels.symm (labels (w.inc (squareLabels p))))) = p
      have old_eq : (labels.symm (labels (w.inc (squareLabels p))) : Fin 11) =
          w.inc (squareLabels p) := labels.symm_apply_apply _
      exact (congrArg (fun k => squareLabels.symm (w.proj k)) old_eq).trans
        ((congrArg squareLabels.symm (fixed (squareLabels p))).trans (squareLabels.symm_apply_apply p))
    have split : (WithLowerSet.map project).comp (WithLowerSet.map embed) =
        ContinuousMap.id (WithLowerSet Square) := by
      ext y
      exact congrArg WithLowerSet.toLowerSet (back (WithLowerSet.ofLowerSet y))
    have chart := pull_chart (categorical (colour i)) _ _ split
    have clean : NoBeat (CategoryOrder twoBase) := noBeatCheck_sound twoBase (by decide +kernel)
    letI : Nontrivial (CategoryOrder twoBase) := Fin.nontrivial_iff_two_le.mpr (by decide)
    have e0 : embed (DiscreteMaxima.apex 0) = point i :=
      Subtype.ext (congrArg (fun k : Fin 11 => (labels k).val) left)
    have e1 : embed (DiscreteMaxima.apex 1) = point j :=
      Subtype.ext (congrArg (fun k : Fin 11 => (labels k).val) right)
    have eq : (0 : Fin 2) = 1 := DiscreteMaxima.categorical_contains_at_most_one_apex clean chart
      (by
        change WithLowerSet.toLowerSet (embed (DiscreteMaxima.apex 0)) ∈ U (colour i)
        rw [e0]; exact hit i)
      (by
        change WithLowerSet.toLowerSet (embed (DiscreteMaxima.apex 1)) ∈ U (colour i)
        rw [e1,same]; exact hit j)
    exact (by decide : (0 : Fin 2) ≠ 1) eq
  have injective : Function.Injective colour := by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (separate lt eq).elim
    · exact same
    · exact (separate gt eq.symm).elim
  simpa using Fintype.card_le_of_injective colour injective

#print axioms survivor_of_pairwise_squares
end FiniteTopology.MarkedOrder.DeepSixShared