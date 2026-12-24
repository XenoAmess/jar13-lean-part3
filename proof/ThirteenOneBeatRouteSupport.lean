module

public import ThirteenOneBeatCoreScreen
public import ThirteenNoBeatDispositionSupport
public import FiniteTopologyCategoryDepthSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology
open FiniteTopology.WeakTwoBlockDrop

theorem noBeat_of_checked_core {n : Nat} {r : Rows} (order : StrictOrder n r)
    (checked : beatFree n r = true) : NoBeat (CategoryOrder order) := by
  intro x
  apply not_or.mp
  intro beat
  have yes := (beatWithin_full_iff order x).mpr beat
  let index : Fin n := x
  have no := List.all_eq_true.mp checked index (List.mem_finRange index)
  change (!beatWithin r (List.range n) index.val) = true at no
  change beatWithin r (List.range n) index.val = true at yes
  simp [yes] at no

theorem has_oneBeat_core_of_certificate {r q : Rows}
    (sourceOrder : StrictOrder 13 r) (coreOrder : StrictOrder 12 q)
    (point : Fin 13) (beat : beatWithin r (List.range 13) point.val = true)
    (deletion : ∀ a b : Fin 12, labelLE r (point.succAbove a) (point.succAbove b) ↔ labelLE q a b) (core : beatFree 12 q = true) :
    ∃ t : CategoryOrder sourceOrder, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} := by
  let t : CategoryOrder sourceOrder := point
  let e : CategoryOrder coreOrder ≃o {z : CategoryOrder sourceOrder // z ≠ t} :=
    deleteMarkOrderIso sourceOrder coreOrder point deletion
  have old := noBeat_of_checked_core coreOrder core
  refine ⟨t,(beatWithin_full_iff sourceOrder t).mp beat,?_⟩
  intro p
  constructor
  · rintro ⟨w,less,least⟩
    apply (old (e.symm p)).1
    refine ⟨e.symm w,e.symm.strictMono less,fun q successor => ?_⟩
    have step := least (e q) (by simpa only [OrderIso.apply_symm_apply] using e.strictMono successor)
    simpa only [OrderIso.symm_apply_apply] using e.symm.monotone step
  · rintro ⟨w,less,greatest⟩
    apply (old (e.symm p)).2
    refine ⟨e.symm w,e.symm.strictMono less,fun q predecessor => ?_⟩
    have step := greatest (e q) (by simpa only [OrderIso.apply_symm_apply] using e.strictMono predecessor)
    simpa only [OrderIso.symm_apply_apply] using e.symm.monotone step

theorem profile_moves_to_mark12 {source target : Rows}
    (order : StrictOrder 13 source) (newOrder : StrictOrder 13 target) (mark : Fin 12)
    {coordinates : List Nat}
    (check : OrderCoordinates source target coordinates)
    (pin : ThirteenShallowEightSeven.labelFromCoords coordinates mark.castSucc = 12)
    (profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows order mark.castSucc) 8 1 7 1) :
    MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows newOrder 12) 8 1 7 1 := by
  letI : Finite (MarkedOrder.ofRows newOrder 12).Point := inferInstanceAs (Finite (Fin 13))
  exact MarkedOrder.HasAtlasProfile.of_orderIso
    (M := MarkedOrder.ofRows order mark.castSucc) (N := MarkedOrder.ofRows newOrder 12)
    (orderIso_from_coordinates order newOrder check) pin profile

#print axioms has_oneBeat_core_of_certificate
#print axioms profile_moves_to_mark12

end ThirteenNoBeatLayout.OneBeatCore
