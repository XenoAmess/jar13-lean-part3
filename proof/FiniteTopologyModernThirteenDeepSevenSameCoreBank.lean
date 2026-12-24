module

public import FiniteTopologyModernThirteenDeepSevenSameTriangularCore
public import FiniteTopologyDeepEightLayoutTools

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open ObstructionStructure DeepSevenMaximalAttachments
open WeakDeletionFiveTwoLayout (listsNondecreasing ListsNondecreasing_mem)

set_option maxHeartbeats 0

/-- One entry for each mask of strict predecessors among earlier labels. -/
def baseWords : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (baseWords n).flatMap fun xs => (List.range (2^n)).map (fun x => xs ++ [x])

theorem baseWords_complete {n : Nat} (lower : Fin n → Nat)
    (bound : ∀ i, lower i < 2 ^ i.val) : List.ofFn lower ∈ baseWords n := by
  induction n with
  | zero => simp [baseWords]
  | succ n ih =>
    rw [List.ofFn_succ_last]
    exact List.mem_flatMap.mpr ⟨_, ih (fun i => lower i.castSucc) (fun i => bound i.castSucc),
      List.mem_map.mpr ⟨_, List.mem_range.mpr (bound (Fin.last n)), rfl⟩⟩

def maskAt (masks : List Nat) (i : Fin n) := masks[i.val]?.getD 0

theorem maskAt_ofFn (f : Fin n → Nat) (i : Fin n) : maskAt (List.ofFn f) i = f i := by
  have index : i.val < (List.ofFn f).length := by simp
  simp only [maskAt,List.getElem?_eq_getElem index,List.getElem_ofFn,Option.getD_some]

def upperChoice (n : Nat) (base : Rows) (mask : Nat) : Bool :=
  (mask != 0) && lowerMaskCheck n base mask &&
    (List.finRange n).all (fun i => mask != extensionPrincipalLower n base i)

def baseValid (n : Nat) (base : Rows) : Bool := orderCheck n base

theorem baseValid_of_strict {n : Nat} {r : Rows} (ord : StrictOrder n r) : baseValid n r = true := by
  simp only [baseValid,orderCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  refine ⟨fun i hi => by simp [ord.irrefl ⟨i,hi⟩],?_⟩
  intro i hi j hj k hk
  by_cases a : strict r i j = true
  · by_cases b : strict r j k = true
    · simp [ord.trans ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ a b]
    · simp [a, Bool.eq_false_iff.mpr b]
  · simp [Bool.eq_false_iff.mpr a]

def coreBank (n k : Nat) : List Rows :=
  (baseWords n).flatMap fun low =>
    let base := triangularRows n (maskAt low)
    if baseValid n base then
      let choices := (List.range (2 ^ n)).filter (upperChoice n base)
      (listsNondecreasing choices k).map fun top => maximalAttachmentRows n k base (maskAt top)
    else []

theorem coreBank_complete (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    {n k : Nat} (size : Fintype.card P = n+k) (topCount : (maxima P).card = k)
    (nontrivial : 1 < n+k) (connected : orderComponentCount P = 1) (clean : NoBeat P) :
    ∃ r ∈ coreBank n k, ∃ ord : StrictOrder (n+k) r, Nonempty (CategoryOrder ord ≃o P) := by
  classical
  obtain ⟨lower, bounded, baseOrd, upper, valid, ord, iso⟩ :=
    core_coordinates P size topCount nontrivial connected clean
  refine ⟨_, ?_, ord, iso⟩
  apply List.mem_flatMap.mpr
  refine ⟨List.ofFn lower,baseWords_complete lower bounded,?_⟩
  have baseSame : triangularRows n (maskAt (List.ofFn lower)) = triangularRows n lower :=
    congrArg (triangularRows n) (funext (maskAt_ofFn lower))
  simp only [baseSame,baseValid_of_strict baseOrd,ite_true]
  apply List.mem_map.mpr
  refine ⟨List.ofFn upper,?_,congrArg (maximalAttachmentRows n k (triangularRows n lower))
    (funext (maskAt_ofFn upper))⟩
  have sorted : (List.ofFn upper).Pairwise (· ≤ ·) := by
    refine List.pairwise_iff_getElem.mpr ?_
    intro i j hi hj ij
    simp only [List.getElem_ofFn]
    exact valid.sorted (show i ≤ j from Nat.le_of_lt ij)
  have choices (value : Nat) (listed : value ∈ List.ofFn upper) :
      value ∈ (List.range (2 ^ n)).filter (upperChoice n (triangularRows n lower)) := by
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp listed
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (valid.bounded t), ?_⟩
    simp only [upperChoice, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨valid.nonempty t,valid.ideal t⟩,
      List.all_eq_true.mpr fun i _ => bne_iff_ne.mpr (valid.nonprincipal t i)⟩
  simpa only [List.length_ofFn] using ListsNondecreasing_mem choices sorted

#print axioms baseWords_complete
#print axioms baseValid_of_strict
#print axioms coreBank_complete

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

