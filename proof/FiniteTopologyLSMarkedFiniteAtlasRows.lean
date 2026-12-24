module

public import FiniteTopologyLSMarkedCanonicalAtlas13

@[expose] public section

namespace FiniteTopology.MarkedOrder

open Topology

def allCodeRows (n : Nat) : Finset Rows :=
  Finset.univ.image (fun f : Fin n → Fin (2^n) => List.ofFn fun i => (f i).val)

private theorem relabelledRows_mem_allCodeRows {n : Nat} (row : Rows) (perm : Equiv.Perm (Fin n)) :
    relabelledRows row perm ∈ allCodeRows n := by
  let f (i : Fin n) : Fin (2^n) :=
    ⟨extensionMask (fun j => if bounded : j < n then
      strict row (perm.symm i) (perm.symm ⟨j,bounded⟩) else false) n,
      extensionMask_bound _ _⟩
  exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩

/-- An exact finite description of the marked classes for a single endpoint
label. Its representatives always have the mark at their final index. -/
def atlasRowsOfProfile (n a i b j : Nat) : Finset Rows :=
  (allCodeRows (n+1)).filter fun row => canonicalAtlasCheck n row a i b j = true

theorem mem_atlasRowsOfProfile (n a i b j : Nat) (row : Rows) :
    row ∈ atlasRowsOfProfile n a i b j ↔ canonicalAtlasCheck n row a i b j = true := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun checked => Finset.mem_filter.mpr ⟨?_,checked⟩⟩
  have key := beq_iff_eq.mp (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨perm,_,same⟩ := Finset.mem_image.mp (markedCanonicalRows_mem row (Fin.last n) (Fin.last n))
  exact (same.trans key) ▸ relabelledRows_mem_allCodeRows row perm

#print axioms mem_atlasRowsOfProfile

end FiniteTopology.MarkedOrder
