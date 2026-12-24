module

public import FiniteTopologyR865OriginalCoreExtremeStructures

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern
open Topology
universe u

/-- A minimum ordinary-category beat core provides an order retraction onto
the corresponding two-minimum bipartite order, with an explicit section. -/
theorem split_bipartite_of_minimum_core
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    {a : Nat} (many : 2 ≤ a) (coreSize : Nat.card t = a + 2)
    (mark : P) (connected : ∀ y, (comparabilitySetoid P).r y mark)
    (before : HasOrdinaryCategory (WithLowerSet P) a) :
    ∃ embed : BipartiteTwoOrder a →o P, ∃ project : P →o BipartiteTwoOrder a,
      ∀ q, project (embed q) = q := by
  obtain ⟨iso⟩ := minimum_ordinary_beat_core_isomorphic path mark connected many coreSize before
  obtain ⟨⟨ret, fixed⟩, _⟩ := path.retained_orderRetraction_and_lowerHomotopy
  let full : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  let embed : BipartiteTwoOrder a →o P :=
    ⟨fun q => (iso.symm q).val, fun _ _ h => iso.symm.monotone h⟩
  let project : P →o BipartiteTwoOrder a :=
    ⟨fun y => iso (ret (full.symm y)), fun _ _ h => iso.monotone (ret.monotone (full.symm.monotone h))⟩
  refine ⟨embed, project, fun q => ?_⟩
  have retEq : ret (full.symm (embed q)) = iso.symm q :=
    Subtype.ext (fixed (full.symm (embed q)) (iso.symm q).property)
  change iso (ret (full.symm (embed q))) = q
  rw [retEq, iso.apply_symm_apply]

#print axioms split_bipartite_of_minimum_core
end FiniteTopology.WeakTwoThirteenSevenTwoModern
