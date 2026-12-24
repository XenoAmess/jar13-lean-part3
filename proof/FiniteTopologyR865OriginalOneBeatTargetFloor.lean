module

public import FiniteTopologyR490FloorUpperBranches
public import FiniteTopologyModernSharpDropProof
import all FiniteTopologyModernSharpDropProof
public meta import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakDeletionFiveTwoThinCore

open Topology
open private bipartiteTwoBase_discrete from FiniteTopologyModernSharpDropProof

def labelLE {n : Nat} (rows : Rows) (x y : Fin n) : Prop :=
  x = y ∨ strict rows x y = true

instance {n : Nat} (rows : Rows) (i j : Fin n) : Decidable (labelLE rows i j) := by
  unfold labelLE
  infer_instance

local instance : DecidableEq (CategoryOrder bipartiteTwoBase) :=
  inferInstanceAs (DecidableEq (Fin 2))

instance : DecidableEq (BipartiteTwoOrder 5) :=
  inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 5))

def encodedLe (p q : BipartiteTwoOrder 5) : Prop :=
  match p, q with
  | .inl v, .inl w => v = w
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr v, .inr w => v = w

instance (p q : BipartiteTwoOrder 5) : Decidable (encodedLe p q) := by
  cases p <;> cases q <;> unfold encodedLe <;> infer_instance

private theorem actualLe {p q : BipartiteTwoOrder 5} (h : encodedLe p q) : p ≤ q := by
  rcases p with p | p <;> rcases q with q | q
  · change p = q at h
    subst q
    exact le_rfl
  · exact DiscreteMaxima.base_le_apex p q
  · exact h.elim
  · change p = q at h
    subst q
    exact le_rfl

structure SplitWitness (n : Nat) where
  lower : Fin 2 → Fin n
  upper : Fin 5 → Fin n
  projection : Fin n → BipartiteTwoOrder 5

def SplitWitness.valid {n : Nat} (r : Rows) (w : SplitWitness n) : Prop :=
  (∀ i j, labelLE r i j → encodedLe (w.projection i) (w.projection j)) ∧
    (∀ i j, labelLE r (w.lower i) (w.upper j)) ∧
    (∀ i, w.projection (w.lower i) = DiscreteMaxima.base i) ∧
    (∀ j, w.projection (w.upper j) = DiscreteMaxima.apex j)

instance {n : Nat} (r : Rows) (w : SplitWitness n) : Decidable (w.valid r) := by
  let check := ((List.finRange n).all fun i => (List.finRange n).all fun j =>
        decide (labelLE r i j → encodedLe (w.projection i) (w.projection j))) &&
    (((List.finRange 2).all fun i => (List.finRange 5).all fun j =>
        decide (labelLE r (w.lower i) (w.upper j))) &&
      (((List.finRange 2).all fun i => decide ((show Fin 2 ⊕ Fin 5 from w.projection (w.lower i)) = Sum.inl i)) &&
        ((List.finRange 5).all fun j => decide (w.projection (w.upper j) = DiscreteMaxima.apex j))))
  have reflect : check = true ↔ w.valid r := by
    simp only [check,SplitWitness.valid,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
    rfl
  exact decidable_of_iff (check = true) reflect

theorem SplitWitness.sound {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (w : SplitWitness n) (ok : w.valid r) :
    ∃ (e : BipartiteTwoOrder 5 →o CategoryOrder ord) (q : CategoryOrder ord →o BipartiteTwoOrder 5),
      ∀ x, q (e x) = x := by
  obtain ⟨projOrder, under, lowerFixed, upperFixed⟩ := ok
  let q : CategoryOrder ord →o BipartiteTwoOrder 5 :=
    ⟨w.projection,fun _ _ h => actualLe (projOrder _ _ h)⟩
  let e : BipartiteTwoOrder 5 →o CategoryOrder ord :=
    ⟨Sum.elim w.lower w.upper, by
      rintro (a | a) (b | b) h
      · obtain rfl := (bipartiteTwoBase_discrete a b).mp h
        exact le_rfl
      · exact under a b
      · exact h.elim
      · obtain rfl := (DiscreteMaxima.apex_le_apex a b).mp h
        exact le_rfl⟩
  refine ⟨e,q,?_⟩
  rintro (i | j)
  · exact lowerFixed i
  · exact upperFixed j

#print axioms SplitWitness.sound

end FiniteTopology.WeakDeletionFiveTwoThinCore

namespace FiniteTopology.WeakDeletionAddFiveTargetFloor

open Topology WeakDeletionFiveTwoThinCore R490FloorChecks

set_option maxHeartbeats 0
set_option maxRecDepth 45000

def targetSplits12 : List (Rows × SplitWitness 12) := [
  ([2040, 3840, 4088, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 4, 5, 6, 7], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([2040, 4088, 3840, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 4, 5, 6, 7], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([3840, 2040, 4088, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![3, 4, 5, 6, 7], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([3840, 4088, 2040, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![3, 4, 5, 6, 7], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inl (0 : Fin 2)]⟩),
  ([3848, 4080, 4088, 256, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([3848, 4088, 4080, 256, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([3856, 4072, 4088, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![3, 5, 6, 7, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 4, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 4]⟩),
  ([3856, 4088, 4072, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![3, 5, 6, 7, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 4]⟩),
  ([3976, 4080, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![4, 5, 6, 7, 8], ![Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([3976, 4088, 4080, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([3984, 4072, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![3, 5, 6, 10, 11], ![Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 3, Sum.inr 4]⟩),
  ([3984, 4088, 4072, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![3, 5, 6, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 3, Sum.inr 4]⟩),
  ([4040, 4080, 4088, 192, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![6, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4040, 4080, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![6, 7, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4040, 4080, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![4, 5, 6, 7, 8], ![Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4040, 4088, 4080, 192, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4040, 4088, 4080, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 6, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4040, 4088, 4080, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4048, 4072, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![3, 5, 9, 10, 11], ![Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4048, 4072, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![6, 7, 8, 9, 10], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4]⟩),
  ([4048, 4072, 4088, 960, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![6, 7, 8, 9, 10], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4]⟩),
  ([4048, 4088, 4072, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![3, 5, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4048, 4088, 4072, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0]⟩),
  ([4048, 4088, 4072, 960, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0]⟩),
  ([4056, 4072, 4080, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4056, 4080, 4072, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![1, 2], ![5, 6, 7, 8, 9], ![Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4072, 3856, 4088, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 5, 6, 7, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 4, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 4]⟩),
  ([4072, 3984, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 5, 6, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 3, Sum.inr 4]⟩),
  ([4072, 4048, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 5, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4072, 4048, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![6, 7, 8, 9, 10], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4]⟩),
  ([4072, 4048, 4088, 960, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![6, 7, 8, 9, 10], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4]⟩),
  ([4072, 4056, 4080, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4072, 4080, 4056, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4072, 4080, 4088, 224, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![5, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4072, 4080, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4072, 4080, 4088, 480, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4072, 4088, 3856, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 6, 7, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 4, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 4]⟩),
  ([4072, 4088, 3984, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 6, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 3, Sum.inr 4]⟩),
  ([4072, 4088, 4048, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4072, 4088, 4048, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 6, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 3, Sum.inr 4]⟩),
  ([4072, 4088, 4048, 960, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![6, 7, 8, 9, 10], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4]⟩),
  ([4072, 4088, 4080, 224, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4072, 4088, 4080, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (1 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4072, 4088, 4080, 480, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4080, 3848, 4088, 256, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4080, 3976, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4080, 4040, 4088, 192, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![6, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4080, 4040, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![6, 7, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4080, 4040, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4080, 4056, 4072, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4080, 4072, 4056, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4080, 4072, 4088, 224, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![5, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4080, 4072, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4080, 4072, 4088, 480, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![5, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 4, Sum.inr 4]⟩),
  ([4080, 4088, 3848, 256, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4080, 4088, 3976, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4080, 4088, 4040, 192, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![6, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4080, 4088, 4040, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4080, 4088, 4040, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4080, 4088, 4072, 224, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![5, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4080, 4088, 4072, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4080, 4088, 4072, 480, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4084, 4088, 2160, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4084, 4088, 2272, 3840, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4084, 4088, 2288, 3840, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 2040, 3840, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 4, 5, 6, 7], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inl (0 : Fin 2)]⟩),
  ([4088, 3840, 2040, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 4, 5, 6, 7], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inl (0 : Fin 2)]⟩),
  ([4088, 3848, 4080, 256, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 3856, 4072, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 5, 6, 7, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 4]⟩),
  ([4088, 3976, 4080, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 3984, 4072, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 5, 6, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4040, 4080, 192, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4040, 4080, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 6, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4040, 4080, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4048, 4072, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 5, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4048, 4072, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4048, 4072, 960, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4072, 3856, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 6, 7, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 4]⟩),
  ([4088, 4072, 3984, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 6, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4072, 4048, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4072, 4048, 896, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 6, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4072, 4048, 960, 3072, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![4, 6, 7, 8, 9], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4072, 4080, 224, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4072, 4080, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![3, 5, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 1, Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4072, 4080, 480, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4080, 3848, 256, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4080, 3976, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4080, 4040, 192, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4080, 4040, 384, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4080, 4040, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4080, 4072, 224, 3840, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 2], ![3, 8, 9, 10, 11], ![Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inr 0, Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]⟩),
  ([4088, 4080, 4072, 448, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4080, 4072, 480, 3584, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4084, 2160, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4084, 2272, 3840, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
  ([4088, 4084, 2288, 3840, 0, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1], ![4, 5, 6, 7, 8], ![Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (1 : Fin 2), Sum.inl (0 : Fin 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 0, Sum.inr 0, Sum.inr 0]⟩),
]

-- 96 distinct checked split certificates.

def targetSplitCheck (n : Nat) (r : Rows) : Bool :=
  if h : n = 12 then
    targetSplits12.any (fun p => (r == p.1) && decide (p.2.valid r))
  else false

def targetFloorCheck (n d : Nat) (r : Rows) : Bool :=
  branchFloorCheck n d r || (decide (d ≤ 5) && targetSplitCheck n r)

theorem targetSplitCheck_sound {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (checked : targetSplitCheck n r = true) {k : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) k) : 5 ≤ k := by
  by_cases count : n = 12
  · subst n
    simp only [targetSplitCheck, dite_true] at checked
    obtain ⟨entry, _, check⟩ := List.any_eq_true.mp checked
    obtain ⟨e, q, split⟩ := entry.2.sound ord (of_decide_eq_true (Bool.and_eq_true_iff.mp check).2)
    have count := card_le_categoricalOpenCover_of_common_bipartiteTwo_rectangle q
      (fun i => e (DiscreteMaxima.base i)) (fun i => split (DiscreteMaxima.base i))
      (Finset.univ : Finset (Fin 5))
      (fun j => e (DiscreteMaxima.apex j.val)) (fun j => split (DiscreteMaxima.apex j.val))
      (fun i j => e.monotone (DiscreteMaxima.base_le_apex i j.val)) cover
    simpa using count
  · simp [targetSplitCheck, count] at checked

theorem targetFloorCheck_sound {n d : Nat} {r : Rows} (ord : StrictOrder n r)
    (checked : targetFloorCheck n d r = true) {k : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) k) : d ≤ k := by
  rcases Bool.or_eq_true_iff.mp checked with branch | split
  · exact branchFloorCheck_sound ord branch cover
  · obtain ⟨w, h⟩ := Bool.and_eq_true_iff.mp split
    exact (of_decide_eq_true w : d ≤ 5).trans (targetSplitCheck_sound ord h cover)

#print axioms targetFloorCheck_sound
end FiniteTopology.WeakDeletionAddFiveTargetFloor
