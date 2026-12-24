module

public import FiniteTopologyR865OriginalThreeMinimaCoreSupport

@[expose] public section

namespace FiniteTopology

open Topology
universe u

theorem ordinary_le_mul_sub_one_of_add_three_beat_core
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t) (core : NoBeat t)
    {a b s : Nat} (many : 2 ≤ a) (target : 2 ≤ b) (extra : 2 ≤ s)
    (coreSize : Nat.card t = a+3) (size : Nat.card P ≤ a+2+s)
    (x : P) (conn : ∀ y, (comparabilitySetoid P).r y x)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) a) (point : IsWeakPoint x)
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    a ≤ 1+s*(b-1) := by
  classical
  let full : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun y => ⟨y, Finset.mem_univ y⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  obtain ⟨⟨ret, fixed⟩, ⟨hom⟩⟩ := path.retained_orderRetraction_and_lowerHomotopy
  let base := ret (full.symm x)
  have coreConnected (y : t) : (comparabilitySetoid t).r y base := by
    have pull : (comparabilitySetoid t).r (ret (full.symm y.val)) base :=
      (conn y.val).lift (fun z : P => ret (full.symm z))
        (fun _ _ e => e.imp (fun le => ret.monotone (full.symm.monotone le))
          (fun le => ret.monotone (full.symm.monotone le)))
    have fixedAt : ret (full.symm y.val) = y :=
      Subtype.ext (fixed (full.symm y.val) y.property)
    exact fixedAt ▸ pull
  have coreOrdinary := ordinary.of_homotopyEquiv
    (((lowerSetHomeomorph full.symm).toHomotopyEquiv).trans hom).symm
  obtain ⟨r, _, _, ⟨iso⟩⟩ := noBeat_connected_ordinary_add_three_orderIso_extremal t base
    coreConnected core many coreOrdinary coreSize
  obtain ⟨incl, fold, retraction⟩ := DepthTwoExtremalOrder.bipartiteTwo_retract a r
  let embed : BipartiteTwoOrder a →o P :=
    ⟨fun q => (iso.symm (incl q)).val, fun _ _ h => iso.symm.monotone (incl.monotone h)⟩
  let project : P →o BipartiteTwoOrder a :=
    ⟨fun y => fold (iso (ret (full.symm y))),
      fun _ _ h => fold.monotone (iso.monotone (ret.monotone (full.symm.monotone h)))⟩
  have split (q : BipartiteTwoOrder a) : project (embed q) = q := by
    have retEq : ret (full.symm (embed q)) = iso.symm (incl q) :=
      Subtype.ext (fixed (full.symm (embed q)) (iso.symm (incl q)).property)
    change fold (iso (ret (full.symm (embed q)))) = q
    rw [retEq, iso.apply_symm_apply]
    exact DFunLike.congr_fun retraction q
  exact ordinary_le_mul_sub_one_of_bipartite_split many target extra
    embed project split (by omega) point cover


theorem no_two_cover_at_ten_point_source_core
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t) (free : NoBeat t) (coreSize : Nat.card t = 10)
    (size : Nat.card P = 13) (x : P) (point : IsWeakPoint x)
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2) : False := by
  have bound := ordinary_le_mul_sub_one_of_add_three_beat_core
    (s := 4) path free (by decide) (by decide) (by decide) coreSize (by omega)
    x connected before point cover
  omega

#print axioms ordinary_le_mul_sub_one_of_add_three_beat_core
#print axioms no_two_cover_at_ten_point_source_core

end FiniteTopology
