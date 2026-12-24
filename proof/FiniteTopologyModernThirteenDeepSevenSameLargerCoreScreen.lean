module

public import FiniteTopologyModernThirteenDeepSevenSameTightCoreNormalForm
public import FiniteTopologyModernThirteenDeepSevenSameCandidateGate
public import FiniteTopologyLSRowConnectivityReflection

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology ObstructionStructure

set_option maxHeartbeats 0
set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

private def coreFullOrderIso {n : Nat} {r : Rows} (order : StrictOrder n r) :
    @OrderIso (ActiveVertices n (List.range n)) (CategoryOrder order)
      (activeOrder order (List.range n)).toLE order.toPartialOrder.toLE :=
  ⟨⟨Subtype.val, fun x => ⟨x, List.mem_range.mpr (show Fin n from x).isLt⟩,
    fun _ => Subtype.ext rfl, fun _ => rfl⟩, Iff.rfl⟩

def coreMinVertex (n : Nat) (r : Rows) (x : Fin n) : Bool :=
  (List.finRange n).all fun y => !strict r y x

def coreMaxVertex (n : Nat) (r : Rows) (x : Fin n) : Bool :=
  (List.finRange n).all fun y => !strict r x y

theorem coreMinVertex_iff {n : Nat} {r : Rows} (order : StrictOrder n r) (x : Fin n) :
    coreMinVertex n r x = true ↔ IsMin (show CategoryOrder order from x) := by
  rw [isMin_iff_forall_not_lt]
  simp only [coreMinVertex,List.all_eq_true,List.mem_finRange,true_implies,Bool.not_eq_true']
  constructor
  · intro h y
    change ¬ strict r (show Fin n from y).val x = true
    simp [h (show Fin n from y)]
  · intro h y
    exact Bool.eq_false_iff.mpr (h y)

theorem coreMaxVertex_iff {n : Nat} {r : Rows} (order : StrictOrder n r) (x : Fin n) :
    coreMaxVertex n r x = true ↔ IsMax (show CategoryOrder order from x) := by
  rw [isMax_iff_forall_not_lt]
  simp only [coreMaxVertex,List.all_eq_true,List.mem_finRange,true_implies,Bool.not_eq_true']
  constructor
  · intro h y
    change ¬ strict r x (show Fin n from y).val = true
    simp [h (show Fin n from y)]
  · intro h y
    exact Bool.eq_false_iff.mpr (h y)

def coreMiddleVertex (n : Nat) (r : Rows) (x : Fin n) : Bool :=
  !(coreMinVertex n r x) && !(coreMaxVertex n r x)

private theorem coreVertexCount_eq {n : Nat} {r : Rows} (order : StrictOrder n r)
    (predicate : Fin n → Bool) (vertices : Finset (CategoryOrder order))
    (members : ∀ x : Fin n, predicate x = true ↔ (show CategoryOrder order from x) ∈ vertices) :
    ((List.finRange n).filter predicate).length = vertices.card := by
  have eq : ((List.finRange n).filter predicate).toFinset = vertices := by
    ext x
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and]
    exact members x
  have congr := congrArg (fun S : Finset (CategoryOrder order) => S.card) eq
  exact (List.toFinset_card_of_nodup (List.nodup_finRange n |>.filter _)).symm.trans congr

def largerCoreCheck (n : Nat) (r : Rows) : Bool :=
  rowConnectivityCheck n r &&
    !((List.range n).any (beatWithin r (List.range n))) &&
    decide (3 ≤ ((List.finRange n).filter (coreMinVertex n r)).length) &&
    decide (n - 11 ≤ ((List.finRange n).filter (coreMiddleVertex n r)).length) &&
    sevenPeakGate r (List.range n)

theorem largerCoreCheck_necessary {n : Nat} {r : Rows} (core : LargeCoreCondition n r) :
    largerCoreCheck n r = true := by
  classical
  obtain ⟨_,order,noBeat,connected,profile,minBound,middleBound⟩ := core
  letI : DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))
  let active := List.range n
  let P := ActiveVertices n active
  letI : PartialOrder P := activeOrder order active
  have bounded (x) (listed : x ∈ active) : x < n := List.mem_range.mp listed
  have linked := (rowConnectivityCheck_iff_orderComponentCount_one order).mpr connected
  have minEq := coreVertexCount_eq order (coreMinVertex n r) (minima (CategoryOrder order))
    (fun x => (coreMinVertex_iff order x).trans mem_minima.symm)
  have midEq := coreVertexCount_eq order (coreMiddleVertex n r) (middle (CategoryOrder order)) (by
    intro x
    have left := not_congr (coreMinVertex_iff order x)
    have right := not_congr (coreMaxVertex_iff order x)
    change coreMiddleVertex n r x = true ↔ (show CategoryOrder order from x) ∈ middle (CategoryOrder order)
    rw [mem_middle]
    simpa only [coreMiddleVertex,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff, IsMiddle]
      using and_congr left right)
  have beatFree : active.any (beatWithin r active) = false := by
    apply Bool.eq_false_iff.mpr
    intro detected
    obtain ⟨x,listed,found⟩ := List.any_eq_true.mp detected
    let chosen : P := ⟨⟨x,bounded x listed⟩,listed⟩
    have beat := (beatWithin_iff_active order bounded chosen).mp found
    have absent := (noBeat_orderIso_iff (coreFullOrderIso order)).mpr noBeat chosen
    exact beat.elim absent.1 absent.2
  letI : Fintype P := Fintype.ofFinite P
  have aligned := profile.of_orderIso (coreFullOrderIso order)
  have allowed := sevenPeakGate_necessary order List.nodup_range bounded aligned.1
  have middle : n - 11 ≤ (middle (CategoryOrder order)).card := middleBound
  have minimum : 3 ≤ (minima (CategoryOrder order)).card := minBound
  simp only [largerCoreCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨⟨⟨⟨linked, beatFree⟩, minEq.symm ▸ minimum⟩,midEq.symm ▸ middle⟩,allowed⟩

def screenedLargeCores (n : Nat) : List Rows :=
  (fixedCoreBank n).filter (largerCoreCheck n)

theorem LargeCoreCondition.mem_screened {n : Nat} {r : Rows} (source : LargeCoreCondition n r) :
    r ∈ screenedLargeCores n :=
  List.mem_filter.mpr ⟨source.1,largerCoreCheck_necessary source⟩

#print axioms largerCoreCheck_necessary
#print axioms LargeCoreCondition.mem_screened

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
