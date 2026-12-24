module

public import FiniteTopologyR139TwoBeatAvoidingCoreFloor
public import FiniteTopologyR490FloorMaxima

@[expose] public section
set_option maxHeartbeats 2300000
set_option maxRecDepth 26000

namespace FiniteTopology.MarkedOrder.DeepSixShared
open Topology R139TwoBeat R490FloorChecks

def SurvivorBound (r : Rows) (x : Fin 11) : Prop :=
  ∀ {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P},
  BeatDeletionPath Finset.univ t → ∀ (seed : StrictOrder 11 r) (labels : CategoryOrder seed ≃o t)
    {b : Nat}, HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ (labels x).val}) b → 4 ≤ b

structure SplitRow where
  address : Nat
  strong : List Nat
  residual : List Nat
  certificates : List AvoidingCoreWitness

def SplitRow.accepts (parents : List Rows) (item : SplitRow) : Bool :=
  match parents[item.address]? with
  | none => false
  | some row =>
    (List.finRange 11).all fun x =>
      noSuccessor row x || item.strong.contains x.val || item.residual.contains x.val ||
      item.certificates.any fun c => decide (c.Valid row x)

theorem SplitRow.route {parents : List Rows} {item : SplitRow}
    (checked : item.accepts parents = true)
    {r : Rows} (atI : parents[item.address]? = some r)
    (seed : StrictOrder 11 r) (x : Fin 11) (nonmax : ¬ IsMax (show CategoryOrder seed from x)) :
    x.val ∈ item.strong ∨ x.val ∈ item.residual ∨ SurvivorBound r x := by
  simp only [accepts,atI] at checked
  have ok := List.all_eq_true.mp checked x (List.mem_finRange x)
  simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((maximal | shared) | rest) | ⟨w,_,good⟩
  · exact False.elim (nonmax ((noSuccessor_iff seed x).mp maximal))
  · exact .inl shared
  · exact .inr (.inl rest)
  · right; right
    intro P _ _ _ t path ord labels b after
    exact w.survivor_floor path ord labels x good after

def SplitVerified (parents : List Rows) (table : List SplitRow) : Prop :=
  ∀ entry ∈ table, entry.accepts parents = true

theorem verified_of_all {parents : List Rows} {table : List SplitRow}
    (checked : table.all (SplitRow.accepts parents) = true) : SplitVerified parents table :=
  List.all_eq_true.mp checked

theorem SplitVerified.append {parents : List Rows} {a b : List SplitRow}
    (ha : SplitVerified parents a) (hb : SplitVerified parents b) : SplitVerified parents (a ++ b) := by
  intro entry hit
  exact (List.mem_append.mp hit).elim (ha entry) (hb entry)

#print axioms SplitRow.route
#print axioms verified_of_all
#print axioms SplitVerified.append

end FiniteTopology.MarkedOrder.DeepSixShared