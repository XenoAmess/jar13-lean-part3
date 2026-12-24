module

public import FiniteTopologyLSFirstSubdivisionBinaryMixedCheck
public import FiniteTopologyLSBinaryTwoWeakDeletion
public import FiniteTopologyLSWeakDeletionFirstCocycleColouring
public import FiniteTopologyLSPackedColourTree

@[expose] public section

namespace FiniteTopology

open Topology HomologyRowCertificate
set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-- A single colouring on which all binary edge and triangle cocycles are exact. -/
def HasFirstMixedCocycleColouring (P : Type*) [PartialOrder P] [Finite P] : Prop :=
  ∃ colour : BarycentricSubdivision P → Fin 2,
    (∀ c : BinaryOneCocycle P, ∃ potential : Fin 2 → P → ZMod 2,
      ∀ (s : BarycentricSubdivision P) {x y : P}, x ∈ s.val → y ∈ s.val → x < y →
        c.weight x y = potential (colour s) x + potential (colour s) y) ∧
    (∀ c : BinaryTwoCocycle P, ∃ potential : Fin 2 → P → P → ZMod 2,
      ∀ (s : BarycentricSubdivision P) (t : OrderTriangle P),
        t.first ∈ s.val → t.middle ∈ s.val → t.last ∈ s.val →
          c.weight t.first t.middle t.last = t.boundaryEval (potential (colour s)))

theorem hasFirstMixedCocycleColouring_of_firstCover {P : Type*} [PartialOrder P] [Finite P]
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2) :
    HasFirstMixedCocycleColouring P :=
  edges_and_triangles_exact_under_firstSubdivision_twoCover cover

/-- Extend a cocycle of an order retract of the survivor across the weak insertion.
Both degrees inherit the same colouring by restricting the source colouring. -/
theorem hasFirstMixedCocycleColouring_of_weakDeletion_retract {P C : Type*}
    [PartialOrder P] [Finite P] [PartialOrder C] [Finite C]
    (mark : P) (weak : IsWeakPoint mark)
    (into : C →o {x : P // x ≠ mark}) (back : {x : P // x ≠ mark} →o C)
    (fixed : ∀ a, back (into a) = a) (source : HasFirstMixedCocycleColouring P) :
    HasFirstMixedCocycleColouring C := by
  classical
  let incl : {x : P // x ≠ mark} →o P := ⟨Subtype.val, fun _ _ h => h⟩
  let f := incl.comp into
  have strict : StrictMono f := by
    intro a b ab
    refine lt_of_le_of_ne (f.monotone ab.le) ?_
    intro equal
    have ba : f b ≤ f a := equal.ge
    have reflected := back.monotone (show into b ≤ into a from ba)
    exact (not_le_of_gt ab) (by simpa only [fixed] using reflected)
  have includes (s : BarycentricSubdivision C) {a : C} (member : a ∈ s.val) :
      f a ∈ (barycentricMap f s).val := by
    rw [barycentricMap_val]
    exact Finset.mem_image.mpr ⟨a, member, rfl⟩
  obtain ⟨colour, edges, triangles⟩ := source
  refine ⟨fun s => colour (barycentricMap f s), ?_, ?_⟩
  · intro c
    obtain ⟨d, same⟩ := BinaryOneCocycle.exists_extension_of_delete_weakPoint mark weak (c.pullback back)
    obtain ⟨potential, exactOn⟩ := edges d
    refine ⟨fun side a => potential side (f a), fun s a b aIn bIn ab => ?_⟩
    have h := same (into a) (into b)
    change d.weight (f a) (f b) = c.weight (back (into a)) (back (into b)) at h
    rw [fixed, fixed] at h
    exact h.symm.trans (exactOn (barycentricMap f s) (includes s aIn) (includes s bIn) (strict ab))
  · intro c
    obtain ⟨d, same⟩ := BinaryTwoCocycle.exists_extension_of_delete_weakPoint mark weak (c.pullback back)
    obtain ⟨potential, exactOn⟩ := triangles d
    refine ⟨fun side a b => potential side (f a) (f b), fun s t aIn bIn cIn => ?_⟩
    let T : OrderTriangle P :=
      ⟨f t.first, f t.middle, f t.last, strict t.first_lt_middle, strict t.middle_lt_last⟩
    have h := same (into t.first) (into t.middle) (into t.last)
    change d.weight T.first T.middle T.last =
      c.weight (back (into t.first)) (back (into t.middle)) (back (into t.last)) at h
    rw [fixed, fixed, fixed] at h
    exact h.symm.trans (exactOn (barycentricMap f s) T
      (includes s aIn) (includes s bIn) (includes s cIn))

theorem firstMixedCocycleColouring_of_labelled_survivor_core
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (before : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {t : Finset {q : P // q ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {n : Nat} {seed : Rows} (core : StrictOrder n seed)
    (labels : CategoryOrder core ≃o t) : HasFirstMixedCocycleColouring (CategoryOrder core) := by
  let Q := {q : P // q ≠ x}
  obtain ⟨⟨ret, fixed⟩, _⟩ := path.orderRetraction_and_lowerHomotopy
  let full : Q →o (Finset.univ : Finset Q) :=
    ⟨fun q => ⟨q, Finset.mem_univ q⟩, fun _ _ le => le⟩
  let into : CategoryOrder core →o Q :=
    ⟨fun c => (labels c).val, fun _ _ le => labels.monotone le⟩
  let back : Q →o CategoryOrder core :=
    ⟨fun q => labels.symm (ret (full q)),
      fun _ _ le => labels.symm.monotone (ret.monotone (full.monotone le))⟩
  have split (c : CategoryOrder core) : back (into c) = c := by
    have stayed : ret (full (labels c).val) = labels c := Subtype.ext (fixed (full (labels c).val) (labels c).property)
    change labels.symm (ret (full (labels c).val)) = c
    rw [stayed, labels.symm_apply_apply]
  exact hasFirstMixedCocycleColouring_of_weakDeletion_retract x weak into back split
    (hasFirstMixedCocycleColouring_of_firstCover before)

structure PackedFirstMixedCocycleCertificate (n : Nat) where
  facets : List Nat
  blockers : Array (FirstCoverCocycleBlocker n)
  tree : String

namespace PackedFirstMixedCocycleCertificate

def supportedFacets (m : Nat) {n : Nat} (blocker : FirstCoverCocycleBlocker n) : List (Fin m) :=
  (List.finRange m).filter fun i => blocker.support.testBit i.val

def check {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (cert : PackedFirstMixedCocycleCertificate n) : Bool :=
  firstCoverFacetsCheck n r cert.facets &&
  cert.blockers.toList.all (FirstCoverCocycleBlocker.check ord cert.facets) &&
  packedColourTreeCheck (cert.blockers.map (supportedFacets cert.facets.length)) cert.tree

theorem denies {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (cert : PackedFirstMixedCocycleCertificate n) (checked : cert.check ord = true) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder ord) := by
  letI : PartialOrder (Fin n) := ord.toPartialOrder
  obtain ⟨localChecks, validTree⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨facetsOK, each⟩ := Bool.and_eq_true_iff.mp localChecks
  rintro ⟨colour, edges, triangles⟩
  let encode (j : Fin 2) : Bool := j.val == 1
  let decode (paint : Bool) : Fin 2 := if paint then 1 else 0
  have inverse (j : Fin 2) : decode (encode j) = j := by
    fin_cases j <;> decide
  let colourCode (i : Fin cert.facets.length) : Bool :=
    encode (colour (firstCoverFacet ord facetsOK i.isLt))
  obtain ⟨index, clause, found, paint, mono⟩ :=
    packedColourTree_unavoidable validTree colourCode
  rw [Array.getElem?_map] at found
  cases hit : cert.blockers[index]? with
  | none => simp [hit] at found
  | some entry =>
    have asClause : supportedFacets cert.facets.length entry = clause := by
      simpa [hit] using found
    have member : entry ∈ cert.blockers.toList := Array.mem_def.mp (Array.mem_of_getElem? hit)
    have evidence := List.all_eq_true.mp each entry member
    have painted : ∀ {i : Nat} (bound : i < cert.facets.length), entry.support.testBit i = true →
        colour (firstCoverFacet ord facetsOK bound) = decode paint := by
      intro i bound includes
      have inList : (⟨i,bound⟩ : Fin cert.facets.length) ∈ clause :=
        asClause ▸ List.mem_filter.mpr ⟨List.mem_finRange _,includes⟩
      simpa only [colourCode, inverse] using congrArg decode (mono ⟨i,bound⟩ inList)
    cases entry with
    | edge w => exact FirstCoverEdgeBlocker.obstructs_colour ord facetsOK evidence colour edges (decode paint) @painted
    | triangle w => exact FirstCoverTriangleBlocker.obstructs_colour ord facetsOK evidence colour triangles (decode paint) @painted

end PackedFirstMixedCocycleCertificate

#print axioms hasFirstMixedCocycleColouring_of_weakDeletion_retract
#print axioms firstMixedCocycleColouring_of_labelled_survivor_core
#print axioms PackedFirstMixedCocycleCertificate.denies

end FiniteTopology
