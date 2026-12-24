module

public import FiniteTopologyR865FourRoofFullProjectedBaseActualTransport
public import FiniteTopologyR865ElevenRoofFourActualSemantics
import all FiniteTopologyLSWideRoofPairRangeCoverage
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour

open Topology ObstructionStructure MaximalCensusReferee R865TallRoofPermutationRoute
open private accepted_wide_pair_range roof_interval_of_member from FiniteTopologyLSWideRoofPairRangeCoverage
universe u

/-- A disposition-ready normal form for one projected base. The local lookup
keeps the original model indices used by the independent proof banks. -/
def ProjectedGeometry (base : Rows) (models : List (Nat × Rows)) : Prop :=
  ∀ {Q : Type u} [PartialOrder Q] {lower : Fin 4 → Nat},
    BeatFreeMaximalAttachment 7 4 base lower →
    ∀ order : StrictOrder 11 (maximalAttachmentRows 7 4 base lower),
      (CategoryOrder order ≃o Q) → 4 ≤ numericMinCount 7 base →
      NoBeat Q → (¬ HeightLEOne Q) →
      ∃ index row, (index, row) ∈ models ∧ TallRoofRelabeling.matches (n := 11) row Q

theorem ProjectedGeometry.of_full_interval {base : Rows} {models : List (Nat × Rows)}
    (part : WideRoofPairRange 7 4 #[base])
    (completeStart : part.first = 0) (completeStop : part.stop = 2^7 * 2^7)
    (indexed : IndexedRoofRouting 11 part.targets models) :
    ProjectedGeometry.{u} base models := by
  intro Q _ lower valid order labels bottom clean tall
  exact FullProjectedBase.covered_actual_attachment_of_full_interval part completeStart
    completeStop indexed valid order labels bottom clean tall

/-- Assemble a projected base from a disjoint checked partition of its first
attachment-pair keys. Each part can be verified in a bounded source module. -/
theorem ProjectedGeometry.of_partition {base : Rows} {models : List (Nat × Rows)}
    {parts : List (WideRoofPairRange 7 4 #[base])}
    (complete : roofIntervalsCover WideRoofPairRange.first WideRoofPairRange.stop
      (2^7 * 2^7) 0 parts = true)
    (indices : ∀ {part}, part ∈ parts → IndexedRoofRouting 11 part.targets models) :
    ProjectedGeometry.{u} base models := by
  intro Q _ lower valid order labels bottom clean tall
  let key := roofPairKey 7 (lower 0) (lower 1)
  have keyBound : key < 2^7 * 2^7 := roofPairKey_lt (valid.bounded 0) (valid.bounded 1)
  obtain ⟨part, present, keyLower, keyUpper⟩ :=
    roof_interval_of_member complete (Nat.zero_le key) keyBound
  have inside (_ : 2 ≤ 4) : roofPairRange 7 part.first part.stop (lower 0) (lower 1) = true :=
    decide_eq_true ⟨keyLower, keyUpper⟩
  have tallRows : ¬ HeightLEOne (CategoryOrder order) := by
    intro shallow
    apply tall
    intro a b c ab bc
    exact shallow (labels.symm.strictMono ab) (labels.symm.strictMono bc)
  have accepted := accepted_wide_pair_range (k := 4) (Or.inl rfl) valid order bottom inside
    (tallRow_of_not_heightLEOne order tallRows)
    (cleanRow_of_noBeat order ((noBeat_orderIso_iff labels).mpr clean))
    (admitted := Std.HashSet.ofList part.targets)
    (Array.all_eq_true'.mp part.checked base (by simp))
  have raw : maximalAttachmentRows 7 4 base lower ∈ part.targets :=
    List.contains_iff_mem.mp (by simpa only [Std.HashSet.contains_ofList] using accepted)
  obtain ⟨index, row, listed, matched⟩ := indices present raw order
  exact ⟨index, row, listed, TallRoofRelabeling.matches_trans matched labels⟩

theorem ProjectedGeometry.extend {base : Rows} {small large : List (Nat × Rows)}
    (geometry : ProjectedGeometry.{u} base small) (retained : small ⊆ large) :
    ProjectedGeometry.{u} base large := by
  intro Q _ lower valid order labels bottom clean tall
  obtain ⟨index, row, listed, matched⟩ := geometry valid order labels bottom clean tall
  exact ⟨index, row, retained listed, matched⟩

/-- Recover the original arbitrary-order geometry once every projected base
is attached to the common original index roster. -/
theorem geometryBank_of_projected_bases {bases : Array Rows}
    (baseCoverage : CoversOrders.{u} 7 bases)
    {models : List (Nat × Rows)}
    (projection : ∀ {base : Rows}, base ∈ bases → ProjectedGeometry.{u} base models) :
    GeometryBank.{u} models := by
  intro Q _ _ _ size top bottom connected clean tall
  obtain ⟨base, member, lower, valid, order, ⟨labels⟩⟩ :=
    covers_beatFreeMaximalAttachments baseCoverage Q size top (by decide) connected clean
  letI : Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin 11))
  have count : 4 ≤ numericMinCount 7 base := by
    calc
      4 ≤ (minima Q).card := bottom
      _ = (minima (CategoryOrder order)).card :=
        (minima_card_orderIso (S := CategoryOrder order) (T := Q) labels).symm
      _ = numericMinCount 11 (maximalAttachmentRows 7 4 base lower) :=
        (numericMinCount_eq_minima order).symm
      _ = numericMinCount 7 base := numericMinCount_attachment valid
  exact projection member valid order labels count clean tall

#print axioms ProjectedGeometry.of_full_interval
#print axioms ProjectedGeometry.of_partition
#print axioms ProjectedGeometry.extend
#print axioms geometryBank_of_projected_bases

end FiniteTopology.R865OriginalElevenRoofFour
