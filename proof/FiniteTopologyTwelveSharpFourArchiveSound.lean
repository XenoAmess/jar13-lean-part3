module

public import FiniteTopologyTwelveSharpFourArchive
public import FiniteTopologyModernMarkedCatalogue
public import FiniteTopologyModernRefinedMarkedDegree

public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.TwelveSharpFourModern

open MarkedOrder

private def pointOf (labels : List Nat) (i : Fin 12) : Fin 12 :=
  ⟨(labels[i.val]?.getD 0) % 12, Nat.mod_lt _ (by decide)⟩

/-- A checked permutation presents the same twelve-point marked relation. -/
private def checkLabels (source target : Rows) (labels : List Nat) : Bool :=
  (pointOf labels (Fin.last 11) == Fin.last 11) &&
    (List.finRange 12).all fun i =>
      (List.finRange 12).all fun j =>
        ((pointOf labels i == pointOf labels j) == (i == j)) &&
          (strict source i j == strict target (pointOf labels i) (pointOf labels j))

private theorem checkLabels_sound {r s : Rows} {labels : List Nat}
    (h : checkLabels r s labels = true) :
    ∃ f : Equiv.Perm (Fin 12), f (Fin.last 11) = Fin.last 11 ∧
      ∀ i j : Fin 12, strict r i j = strict s (f i) (f j) := by
  simp only [checkLabels, Bool.and_eq_true] at h
  obtain ⟨fixed, matrix⟩ := h
  have pair i j := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp matrix i (List.mem_finRange i)) j (List.mem_finRange j))
  have inj : Function.Injective (pointOf labels) := by
    intro i j same
    have eq := beq_iff_eq.mp (pair i j).1
    exact beq_iff_eq.mp (by simpa [same] using eq.symm)
  let e := Equiv.ofBijective (pointOf labels) ⟨inj, Finite.surjective_of_injective inj⟩
  exact ⟨e, beq_iff_eq.mp fixed, fun i j => beq_iff_eq.mp (pair i j).2⟩

private def verifiedEntry (entry : ArchiveEntry) : Bool :=
  match representatives[entry.classNumber]? with
  | none => false
  | some model => checkLabels model entry.source entry.labels

private def representativeLookup : List Rows :=
  representativeIndices.filterMap fun i => archive[i]?.map ArchiveEntry.source

private theorem checkedRepresentatives :
    representatives.all (orderCheck 12) = true := by decide +kernel

private theorem checkedTransports :
    archive.all verifiedEntry = true := by decide +kernel

private theorem checkedRepresentativeLookup :
    representativeLookup = representatives := by decide +kernel

private theorem checkedKeys :
    representatives.map (fun r => markedDegreeFingerprint r (Fin.last 11)) = expectedKeys :=
  by decide +kernel

private theorem keysNodup : expectedKeys.Nodup := by decide

private theorem representativeCount : representatives.length = 88 := rfl

theorem representativeOrder {r : Rows} (h : r ∈ representatives) : StrictOrder 12 r :=
  orderCheck_sound (List.all_eq_true.mp checkedRepresentatives r h)

private theorem constructArchiveOrder {r s : Rows} (order : StrictOrder 12 r)
    (e : Equiv.Perm (Fin 12)) (compares : ∀ i j : Fin 12, strict r i j = strict s (e i) (e j)) :
    StrictOrder 12 s := by
  have pulled (i j : Fin 12) : strict s i j = strict r (e.symm i) (e.symm j) := by
    simpa only [e.apply_symm_apply] using (compares (e.symm i) (e.symm j)).symm
  constructor
  · intro i
    rw [pulled]
    exact order.irrefl _
  · intro i j k ij jk
    rw [pulled] at ij jk ⊢
    exact order.trans _ _ _ ij jk

private theorem mapping {entry : ArchiveEntry} (listed : entry ∈ archive) :
    ∃ r, r ∈ representatives ∧
      ∃ e : Equiv.Perm (Fin 12), e (Fin.last 11) = Fin.last 11 ∧
        ∀ i j : Fin 12, strict r i j = strict entry.source (e i) (e j) := by
  have h := List.all_eq_true.mp checkedTransports entry listed
  unfold verifiedEntry at h
  cases lookup : representatives[entry.classNumber]? with
  | none => simp [lookup] at h
  | some r =>
    exact ⟨r, List.mem_of_getElem? lookup, checkLabels_sound (by simpa [lookup] using h)⟩

theorem archiveOrder {entry : ArchiveEntry} (listed : entry ∈ archive) : StrictOrder 12 entry.source := by
  obtain ⟨_, valid, e, _, compares⟩ := mapping listed
  exact constructArchiveOrder (representativeOrder valid) e compares

theorem archive_covers {entry : ArchiveEntry} (listed : entry ∈ archive) :
    ∃ r, ∃ valid : r ∈ representatives,
      MarkedIsomorphic (ofRows (representativeOrder valid) (Fin.last 11))
        (ofRows (archiveOrder listed) (Fin.last 11)) := by
  obtain ⟨_, valid, e, fixed, compares⟩ := mapping listed
  have marked := (markedIsoCheck_iff (representativeOrder valid) (archiveOrder listed)).mpr ⟨e, fixed, compares⟩
  obtain ⟨transport, pinned⟩ := (markedIsoCheck_iff_orderIso
    (representativeOrder valid) (archiveOrder listed)).mp marked
  exact ⟨_, valid, ⟨transport, pinned⟩⟩

private theorem representative_in_archive {r : Rows} (listed : r ∈ representatives) :
    ∃ entry ∈ archive, entry.source = r := by
  rw [← checkedRepresentativeLookup] at listed
  obtain ⟨i, _, produced⟩ := List.mem_filterMap.mp listed
  cases lookup : archive[i]? with
  | none => simp [lookup] at produced
  | some entry => exact ⟨entry, List.mem_of_getElem? lookup, by simpa [lookup] using produced⟩

/-- The marked orders represented by the fixed list of 108 archived presentations. -/
def FromArchive (M : MarkedOrder.{0}) : Prop :=
  ∃ entry : ArchiveEntry, ∃ listed : entry ∈ archive,
    MarkedIsomorphic (ofRows (archiveOrder listed) (Fin.last 11)) M

private theorem iso_of_sameRows {r s : Rows} (same : r = s)
    (left : StrictOrder 12 r) (right : StrictOrder 12 s) :
    MarkedIsomorphic (ofRows left (Fin.last 11)) (ofRows right (Fin.last 11)) := by
  subst s
  exact MarkedIsomorphic.refl _

private theorem get_listed (i : Fin representatives.length) :
    representatives[i.val]'i.isLt ∈ representatives := List.getElem_mem i.isLt

private def archiveModel (i : Fin representatives.length) : {M // FromArchive M} := by
  let order := representativeOrder (get_listed i)
  refine ⟨ofRows order (Fin.last 11), ?_⟩
  obtain ⟨entry, listed, same⟩ := representative_in_archive (get_listed i)
  exact ⟨entry, listed, iso_of_sameRows same (archiveOrder listed) order⟩

private theorem distinctFingerprints :
    (representatives.map (fun r => markedDegreeFingerprint r (Fin.last 11))).Nodup :=
  checkedKeys.symm ▸ keysNodup

def archiveCatalogue : Catalogue FromArchive representatives.length where
  entry := archiveModel
  covers := by
    rintro ⟨M, entry, listed, original⟩
    obtain ⟨r, valid, matched⟩ := archive_covers listed
    obtain ⟨i, inBounds, same⟩ := List.mem_iff_getElem.mp valid
    let j : Fin representatives.length := ⟨i, inBounds⟩
    have move := iso_of_sameRows same (representativeOrder (get_listed j)) (representativeOrder valid)
    exact ⟨j, move.trans (matched.trans original)⟩
  distinct := by
    intro i j similar
    obtain ⟨e, pinned⟩ := similar
    have keyEq := markedDegreeFingerprint_eq_of_iso
      (representativeOrder (get_listed i)) (representativeOrder (get_listed j)) e pinned
    have injective := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ distinctFingerprints)).mp distinctFingerprints
    have same := injective _ (get_listed i) _ (get_listed j) keyEq
    exact Fin.ext ((List.Nodup.of_map _ distinctFingerprints).getElem_inj.mp same)

/-- The historical archive has exactly 88 marked isomorphism classes. -/
theorem card_archive : Nat.card (MarkedClasses FromArchive) = 88 :=
  archiveCatalogue.card_classes.trans representativeCount

#print axioms archive_covers
#print axioms card_archive

end FiniteTopology.TwelveSharpFourModern