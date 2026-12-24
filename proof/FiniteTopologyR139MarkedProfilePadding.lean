module

public import FiniteTopologyLSMarkedPaddingProfileSound
public import FiniteTopologyTopologicalEncoding

@[expose] public section

namespace FiniteTopology.MarkedOrder

open Topology

private theorem pendant_descriptor_allowed {n : Nat} {row : Rows}
    (order : StrictOrder n row) {mark donor : Fin n} (different : donor ≠ mark) :
    (⟨extensionPrincipalLower n row donor, 0⟩ : DownUpDescriptor) ∈
      markedBeatInsertionDescriptors row mark := by
  apply (mem_markedBeatInsertionDescriptors_iff order).mpr
  let d : DownUpDescriptor := ⟨extensionPrincipalLower n row donor, 0⟩
  have above (x : Fin n) : d.above.testBit x = false := by simp [d]
  have below (x : Fin n) :
      d.below.testBit x = true ↔ x = donor ∨ strict row x donor = true :=
    testBit_principalLower row donor x
  change d.Admissible n row ∧ d.IsMarkedBeatInsertion row mark
  refine ⟨⟨principalLower_bound row donor, Nat.two_pow_pos _, ?_, ?_, ?_⟩,
    ⟨donor, different, Or.inr ⟨below, ?_⟩⟩⟩
  · intro x y xy present
    apply (below x).mpr
    rcases (below y).mp present with rfl | belowDonor
    · exact Or.inr xy
    · exact Or.inr (order.trans x y donor xy belowDonor)
  · intro x _ _ impossible
    exact False.elim (Bool.false_ne_true ((above x).symm.trans impossible))
  · intro _ y _ impossible
    exact False.elim (Bool.false_ne_true ((above y).symm.trans impossible))
  · intro x impossible
    exact False.elim (Bool.false_ne_true ((above x).symm.trans impossible))

private theorem exists_other_point (M : MarkedOrder.{0}) {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j) : ∃ v : M.Point, v ≠ M.mark := by
  classical
  letI : Finite M.Point := actual.2.choose
  letI : Fintype M.Point := Fintype.ofFinite _
  rcases actual.2.choose_spec.2.holds.1 with lower | upper
  · letI := lower
    obtain ⟨p⟩ : Nonempty (WithUpperSet {v : M.Point // v < M.mark}) := inferInstance
    exact ⟨(WithUpperSet.ofUpperSet p).val, (WithUpperSet.ofUpperSet p).property.ne⟩
  · letI := upper
    obtain ⟨p⟩ : Nonempty (WithUpperSet {v : M.Point // M.mark < v}) := inferInstance
    exact ⟨(WithUpperSet.ofUpperSet p).val, (WithUpperSet.ofUpperSet p).property.ne.symm⟩

/-- Adding a maximal point just above a nonmarked vertex preserves both profiles. -/
theorem exists_atlas_profile_succ (M : MarkedOrder.{0}) {n a i b j : Nat}
    (size : Nat.card M.Point = n) (actual : HasAtlasProfile M a i b j) :
    ∃ N : MarkedOrder.{0}, Nat.card N.Point = n + 1 ∧ HasAtlasProfile N a i b j := by
  classical
  letI : Finite M.Point := actual.2.choose
  obtain ⟨point, point_ne⟩ := exists_other_point M actual
  obtain ⟨row, order, _, ⟨encode⟩⟩ := exists_strictOrder_rows M.Point size
  let labels : M.Point ≃o CategoryOrder order := encode
  let mark : Fin n := labels M.mark
  let donor : Fin n := labels point
  have different : donor ≠ mark := fun equal => point_ne (labels.injective equal)
  let d : DownUpDescriptor := ⟨extensionPrincipalLower n row donor, 0⟩
  have admissible : d ∈ markedBeatInsertionDescriptors row mark :=
    pendant_descriptor_allowed order different
  have listed : appendDownUp n row d ∈ markedPaddingRows row mark 1 :=
    mem_markedPaddingRows_succ.mpr
      ⟨row, by simp [markedPaddingRows], d,
        by simpa only [show retainedLabel mark 0 = mark from Fin.ext rfl] using admissible, rfl⟩
  obtain ⟨expanded, lifted⟩ := markedPaddingRows_sound order mark listed
  let N := ofRows expanded (retainedLabel mark 1)
  letI : Finite (ofRows order mark).Point := inferInstanceAs (Finite (Fin n))
  letI : Finite N.Point := inferInstanceAs (Finite (Fin (n+1)))
  have seed : HasAtlasProfile (ofRows order mark) a i b j := actual.of_orderIso labels rfl
  obtain ⟨changed, _, connected, profiles⟩ := seed
  obtain ⟨equiv, components⟩ := lifted 2 2 a i 2 2 b j
  have sizeN : Nat.card N.Point = n + 1 := by
    change Nat.card (Fin (n+1)) = n + 1
    simp
  exact ⟨N, sizeN, changed, inferInstance, components.trans connected, equiv.mpr profiles⟩

/-- A realized profile at most a fixed size can be realized at that exact size. -/
theorem exists_atlas_profile_at_cap (M : MarkedOrder.{0}) {cap a i b j : Nat}
    (size : Nat.card M.Point ≤ cap) (actual : HasAtlasProfile M a i b j) :
    ∃ N : MarkedOrder.{0}, Nat.card N.Point = cap ∧ HasAtlasProfile N a i b j := by
  induction size with
  | refl => exact ⟨M, rfl, actual⟩
  | step _ ih =>
    obtain ⟨N, count, profile⟩ := ih
    exact exists_atlas_profile_succ N count profile

#print axioms exists_atlas_profile_succ
#print axioms exists_atlas_profile_at_cap

end FiniteTopology.MarkedOrder
