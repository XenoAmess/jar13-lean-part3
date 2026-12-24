module

public import FiniteTopologyR490FloorCoreSoundness
public import FiniteTopologyR490FloorMarkedCover
public import FiniteTopologyLSWeakDeletionCachedBeatRows
public import FiniteTopologyPaddedWeakRestoration
import all FiniteTopologyR865OriginalCoreExtremeStructures
import all FiniteTopologyModernSharpDropProof
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat R490FloorChecks
open private beatDeletion_ordinary_connected not_isolated_of_connected from FiniteTopologyModernSharpDropProof
open private mapUpBeat mapDownBeat from FiniteTopologyR865OriginalCoreExtremeStructures

set_option maxRecDepth 25000
set_option maxHeartbeats 0

/-- The original one-beat gate for the two strata with empty cover banks. -/
def smallOneBeatCheck (n m k a : Nat) (r : Rows) : Bool :=
  R490FloorChecks.coreRejected n m k a r ||
    (WeakDeletionMaskedBeat.cachedBeatRows n r).all (R490FloorChecks.markedCoverFloorWithCore n 4 [])

theorem small_floor_of_original_level_check {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {m t k a b : Nat} (aPos : 0 < a)
    (checked : (layouts m t k).all (smallOneBeatCheck (m+t+k) m k a) = true)
    (x : P) (point : IsWeakPoint x) (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    {v : P} (beat : UpBeat v ∨ DownBeat v) (core : NoBeat {y : P // y ≠ v})
    (many : 1 < Nat.card {y : P // y ≠ v})
    (smallLevels : letI : Fintype {y : P // y ≠ v} := Fintype.ofFinite _
      (minima {y : P // y ≠ v}).card = m ∧ (middle {y : P // y ≠ v}).card = t ∧
        (maxima {y : P // y ≠ v}).card = k)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    4 ≤ b := by
  classical
  let Q := {y : P // y ≠ v}
  letI : Fintype Q := Fintype.ofFinite _
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp many
  obtain ⟨ordinary, base, reaches⟩ := beatDeletion_ordinary_connected x connected beat before
  obtain ⟨mins,mids,maxs⟩ := smallLevels
  have noIsolated := not_isolated_of_connected base reaches
  obtain ⟨r, found, sorted, coreOrder,⟨e⟩⟩ :=
    covers_of_levels_sorted_minima core noIsolated mins mids maxs
  have coreSize : Nat.card Q = m+t+k := by
    have size := Nat.card_congr e.toEquiv
    change Nat.card (Fin (m+t+k)) = Nat.card Q at size
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using size.symm
  have complementSize : Nat.card Q + 1 = Nat.card P := by
    simp only [Q, Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    have positive : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have valid := List.all_eq_true.mp checked r found
  have conn (i : CategoryOrder coreOrder) :
      (comparabilitySetoid (CategoryOrder coreOrder)).r i (e.symm base) := by
    have brought : (comparabilitySetoid (CategoryOrder coreOrder)).r
        (e.symm (e i)) (e.symm base) := (reaches (e i)).lift e.symm
      (fun _ _ h => h.imp (fun le => e.symm.monotone le) (fun le => e.symm.monotone le))
    simpa only [OrderIso.symm_apply_apply] using brought
  have old := ordinary.of_homeomorph (lowerSetHomeomorph e)
  have coreFree := (noBeat_orderIso_iff e).mpr core
  have gate := coreValid coreOrder aPos sorted (count_of_iso coreOrder e maxs) coreFree _ conn old
  have padding : (WeakDeletionMaskedBeat.cachedBeatRows (m+t+k) r).all
      (R490FloorChecks.markedCoverFloorWithCore (m+t+k) 4 []) = true := by
    simpa only [smallOneBeatCheck, gate, Bool.false_or] using valid
  let full : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun y => ⟨y,Finset.mem_univ y⟩, fun _ => rfl,fun _ => rfl⟩, Iff.rfl⟩
  let erased := (Finset.univ : Finset P).erase v
  let p : (Finset.univ : Finset P) := full.symm v
  have pBeat : UpBeat p ∨ DownBeat p :=
    beat.elim (Or.inl ∘ mapUpBeat full.symm) (Or.inr ∘ mapDownBeat full.symm)
  have path : BeatDeletionPath (Finset.univ : Finset P) erased := .step p pBeat (.done erased)
  let eraseIso : erased ≃o Q :=
    ⟨Equiv.subtypeEquivRight (fun y => by simp [erased,Q]), Iff.rfl⟩
  obtain ⟨u,raw,order,trace,encoding,⟨label⟩⟩ := path.encode coreOrder (e.trans eraseIso.symm)
  let sourceIso := label.trans full
  have actualSize : u = (m+t+k)+1 := by
    have n := Nat.card_congr sourceIso.toEquiv
    change Nat.card (Fin u) = Nat.card P at n
    have eq : u = Nat.card P := by simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using n
    omega
  subst u
  have count : trace.length = 1 := by have len := encoding.length; omega
  have foundRaw := encoding.mem_beatPaddingRows
  rw [count] at foundRaw
  simp only [beatPaddingRows,Nat.add_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil] at foundRaw
  have tested := List.all_eq_true.mp padding raw ((cachedBeatRows_eq (m+t+k) r).symm ▸ foundRaw)
  let mark := sourceIso.symm x
  have hx : sourceIso mark = x := sourceIso.apply_symm_apply x
  have weakLocal := (isWeakPoint_orderIso_iff sourceIso mark).mpr (hx.symm ▸ point)
  have nonBeatLocal : ¬ (UpBeat mark ∨ DownBeat mark) := fun h =>
    notBeat (hx ▸ (h.elim (Or.inl ∘ mapUpBeat sourceIso) (Or.inr ∘ mapDownBeat sourceIso) :
      UpBeat (sourceIso mark) ∨ DownBeat (sourceIso mark)))
  let deletion : {y : CategoryOrder order // y ≠ mark} ≃o {y : P // y ≠ x} :=
    ⟨sourceIso.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = mark) ↔ (sourceIso y = x)
      rw [← hx, sourceIso.injective.eq_iff])), sourceIso.map_rel_iff'⟩
  have empty : TargetFloorBank 4 [] := by
    intro n b row checked length member cover
    exact (List.not_mem_nil member).elim
  exact floor_of_marked_cover_check order tested empty mark weakLocal nonBeatLocal
    (after.of_homeomorph (lowerSetHomeomorph deletion))

#print axioms small_floor_of_original_level_check

end FiniteTopology.WeakTwoThirteenSevenTwoModern
