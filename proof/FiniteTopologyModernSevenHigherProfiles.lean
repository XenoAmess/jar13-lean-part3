module

public import FiniteTopologyModernCocycleClique
public import FiniteTopologyModernSevenHeightOneProfiles
public import FiniteTopologyModernSecondCoverSuborderCheck
public import FiniteTopologyModernSevenSameIntermediate1

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints

open Topology

structure PairCycle (n : Nat) where
  low : Fin n
  otherLow : Fin n
  weights : Rows

def PairCycle.check {n : Nat} (w : PairCycle n) (r : Rows) (i j : Fin n) : Bool :=
  strict r w.low i && strict r w.low j && strict r w.otherLow i && strict r w.otherLow j &&
  (List.finRange n).all (fun v => !strict w.weights v v) &&
  (List.finRange n).all (fun x => (List.finRange n).all
    (fun y => !strict r x y || (List.finRange n).all
      (fun z => !strict r y z || (strict w.weights x z ==
        (strict w.weights x y ^^ strict w.weights y z))))) &&
  decide (binaryWeight (strict w.weights w.low i) - binaryWeight (strict w.weights w.low j) -
    binaryWeight (strict w.weights w.otherLow i) + binaryWeight (strict w.weights w.otherLow j) ≠ 0)

theorem ordinary_of_pairCycles {n k : Nat} {r : Rows} (ord : StrictOrder n r)
    (tips : Fin k → Fin n) (cycle : Fin k → Fin k → PairCycle n)
    (checked : (List.finRange k).all (fun i => (List.finRange k).all fun j =>
      decide (i = j) || (cycle i j).check r (tips i) (tips j)) = true)
    (upper : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) k) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) k := by
  apply ordinary_of_cocycle_clique (P := CategoryOrder ord) (fun i => tips i) ?_ upper
  intro i j neq
  let w := cycle i j
  have row := List.all_eq_true.mp checked i (List.mem_finRange i)
  have pair := List.all_eq_true.mp row j (List.mem_finRange j)
  have verify : w.check r (tips i) (tips j) = true :=
    (Bool.or_eq_true_iff.mp pair).resolve_left (by simp [neq])
  simp only [PairCycle.check, Bool.and_eq_true, decide_eq_true_eq] at verify
  obtain ⟨⟨⟨⟨⟨⟨ai, aj⟩, bi⟩, bj⟩, diag⟩, tri⟩, nonzero⟩ := verify
  let weights := fun (a b : Fin n) => strict w.weights a b
  have atDiag (a : Fin n) : weights a a = false := by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp diag a (List.mem_finRange a)
  have additive (a b c : Fin n) (ab : strict r a b = true)
      (bc : strict r b c = true) : weights a c = (weights a b ^^ weights b c) := by
    have hAB := List.all_eq_true.mp (List.all_eq_true.mp tri a (List.mem_finRange a))
      b (List.mem_finRange b)
    simp only [ab, Bool.not_true, Bool.false_or] at hAB
    have hBC := List.all_eq_true.mp hAB c (List.mem_finRange c)
    simpa only [bc, Bool.not_true, Bool.false_or, beq_iff_eq] using hBC
  exact ⟨w.low, w.otherLow, encodedBinaryCocycle ord weights atDiag additive,
    Or.inr ai, Or.inr aj, Or.inr bi, Or.inr bj, nonzero⟩

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem profile_lift_checked_beat {n : Nat} {r q : Rows} {b d : Nat}
    (ord : StrictOrder (n+1) r) (small : StrictOrder n q) (y w : Fin (n+1))
    (beat : (strict r y w = true ∧ ∀ z : Fin (n+1), strict r y z = true → leEncoded r w z = true) ∨
      (strict r w y = true ∧ ∀ z : Fin (n+1), strict r z y = true → leEncoded r z w = true))
    (cmp : ∀ a c : Fin n, strict q a c = strict r (y.succAbove a) (y.succAbove c))
    (profile : OrderCategoryDepthAt (CategoryOrder small) 2 2 b d) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 b d := by
  have deletion : UpBeat (show CategoryOrder ord from y) ∨ DownBeat (show CategoryOrder ord from y) := by
    rcases beat with ⟨first, least⟩ | ⟨first, greatest⟩
    · exact Or.inl ⟨w, first, fun z yz => (leEncoded_iff ord _ _).mp (least z yz)⟩
    · exact Or.inr ⟨w, first, fun z zy => (leEncoded_iff ord _ _).mp (greatest z zy)⟩
  exact (orderCategoryDepthAt_iff_of_beatDeletion deletion).mpr (profile.of_orderIso
    (TwelveDeepSevenSame.chosenLabelDeleteIso ord small y cmp).symm)

#print axioms ordinary_of_pairCycles
#print axioms profile_lift_checked_beat

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints