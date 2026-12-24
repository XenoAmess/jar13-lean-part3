module

public import FiniteTopologyR865OriginalMaximalGroupCover
public import FiniteTopologyR490FloorMaxima
public import FiniteTopologyWeakPointSpace
public import FiniteTopologyLS

@[expose] public section

/-! Check encoded categorical covers by grouped principal opens. -/

namespace FiniteTopology.MaximalGroupCover
open Topology R490FloorChecks

def insideGroup {n : Nat} (r : Rows) (g : List (Fin n)) (x : Nat) : Bool :=
  g.any fun y => leEncoded r x y.val

def checkGroups (n : Nat) (r : Rows) (groups : List (List (Fin n))) : Bool :=
  ((List.finRange n).all fun x => !noSuccessor r x || groups.any (·.contains x)) &&
  groups.all fun group =>
    greedyBeatContraction r n ((List.range n).filter (insideGroup r group))

theorem cover_of_checkGroups {n : Nat} {r : Rows} (ord : StrictOrder n r)
    {groups : List (List (Fin n))} (checked : checkGroups n r groups = true) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) groups.length := by
  letI : Finite (CategoryOrder ord) := inferInstanceAs (Finite (Fin n))
  let G (j : Fin groups.length) : Set (CategoryOrder ord) :=
    {q | (show Fin n from q) ∈ groups.get j}
  obtain ⟨covers,contracts⟩ := Bool.and_eq_true_iff.mp checked
  refine hasCategoricalOpenCover_of_principal_groups G ?_ ?_
  · intro j
    let g := groups.get j
    let f := insideGroup r g
    have checkedGroup := List.all_eq_true.mp contracts g (List.get_mem groups j)
    have within : ∀ v ∈ (List.range n).filter f, v < n :=
      fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    have room : ((List.range n).filter f).length ≤ n+1 := by
      simpa using (List.length_filter_le f (List.range n)).trans
        (by simp : (List.range n).length ≤ n+1)
    have actual := (greedyBeatContraction_iff ord (fuel := n)
      (List.nodup_range.filter f) within room).mp checkedGroup
    have witness (x : Fin n) :
        f x.val = true ↔ ∃ q ∈ G j, ord.toPartialOrder.le x q := by
      constructor
      · intro covered
        obtain ⟨q, hq, hl⟩ := List.any_eq_true.mp covered
        exact ⟨q, hq, (leEncoded_iff ord x q).mp hl⟩
      · rintro ⟨q, hq, hl⟩
        exact List.any_eq_true.mpr ⟨q, hq, (leEncoded_iff ord x q).mpr hl⟩
    exact (contractible_upperSet_iff_lowerSet _).mp
      ((activeContractible_full_filter_iff ord f (fun x => ∃ q ∈ G j, ord.toPartialOrder.le x q) witness).mp actual)
  · intro q maximum
    have covered := List.all_eq_true.mp covers (show Fin n from q) (List.mem_finRange _)
    rw [(noSuccessor_iff ord q).mpr maximum, Bool.not_true, Bool.false_or] at covered
    obtain ⟨g, hg, hm⟩ := List.any_eq_true.mp covered
    obtain ⟨j, hj⟩ := List.get_of_mem hg
    exact ⟨j, show (show Fin n from q) ∈ groups.get j by
      rw [hj]; exact List.contains_iff_mem.mp hm⟩

#print axioms cover_of_checkGroups
end FiniteTopology.MaximalGroupCover
