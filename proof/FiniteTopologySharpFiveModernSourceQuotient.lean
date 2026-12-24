module

public import FiniteTopologyModernMarkedCatalogue
public import FiniteTopologySharpFiveModernArchiveOrder
public import FiniteTopologySharpFiveModernDistinct

public section

namespace FiniteTopology.SharpFiveModern

open MarkedOrder

/-- The marked orders appearing in the fixed original sharp-rise archive. -/
@[expose] def FromArchive (M : MarkedOrder.{0}) : Prop :=
  ∃ entry : Entry, ∃ listed : entry ∈ archive,
    MarkedIsomorphic (ofRows (checked_archive_order listed) (Fin.last 12)) M

private theorem markedIso_of_equalRows {r s : Rows} (same : r = s)
    (left : StrictOrder 13 r) (right : StrictOrder 13 s) :
    MarkedIsomorphic (ofRows left (Fin.last 12)) (ofRows right (Fin.last 12)) := by
  subst s
  exact MarkedIsomorphic.refl _

private theorem get_source_listed (i : Fin sourceRepresentatives.length) :
    sourceRepresentatives[i.val]'i.isLt ∈ sourceRepresentatives :=
  List.getElem_mem i.isLt

private def archivedModel (i : Fin sourceRepresentatives.length) : {M // FromArchive M} := by
  let order := sourceOrder (get_source_listed i)
  refine ⟨ofRows order (Fin.last 12), ?_⟩
  obtain ⟨e, found, eq⟩ := source_rep_in_archive (get_source_listed i)
  exact ⟨e, found, markedIso_of_equalRows eq (checked_archive_order found) order⟩

def sourceCatalogue : Catalogue FromArchive sourceRepresentatives.length where
  entry := archivedModel
  covers := by
    rintro ⟨M, entry, listed, recognized⟩
    obtain ⟨representative, listedRep, _, _, _, order, label, fixed⟩ := archive_covers_orders listed
    obtain ⟨i, inBounds, same⟩ := List.mem_iff_getElem.mp listedRep
    let j : Fin sourceRepresentatives.length := ⟨i,inBounds⟩
    have move := markedIso_of_equalRows same (sourceOrder (get_source_listed j)) order
    exact ⟨j, move.trans ((show MarkedIsomorphic _ _ from ⟨label, fixed⟩).trans recognized)⟩
  distinct := by
    intro i j similar
    have noDup := List.Nodup.of_map _ (source_keys_verified.symm ▸ source_keys_nodup)
    by_contra unequal
    have mismatch : sourceRepresentatives[i.val]'i.isLt ≠ sourceRepresentatives[j.val]'j.isLt :=
      fun eq => unequal (Fin.ext (noDup.getElem_inj.mp eq))
    exact pairwise_marked_source_classes (get_source_listed i) (get_source_listed j) mismatch similar

theorem card_source_archive : Nat.card (MarkedClasses FromArchive) = 211 :=
  sourceCatalogue.card_classes.trans archive_counts.2.1

#print axioms card_source_archive

end FiniteTopology.SharpFiveModern
