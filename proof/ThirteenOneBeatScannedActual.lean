module

public import ThirteenOneBeatCanonicalCoordinates
public import ThirteenOneBeatAnchoredScanner
public import ThirteenOneBeatDeepCoreBank

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

theorem shallow_source_rules_out_deep_beat_core (M : MarkedOrder.{0})
    (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    {point : M.Point} (beat : UpBeat point ∨ DownBeat point)
    {r : Rows} (coreOrder : StrictOrder 12 r)
    (coreIso : CategoryOrder coreOrder ≃o {z : M.Point // z ≠ point}) :
    r ∉ deepCoreRows := by
  classical
  intro inside
  obtain ⟨_,finite,_,ends⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have claim := MarkedOrder.WeakDeletionProfiles.holds ends
  have inherited := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp claim.2.1
  obtain ⟨_,_,stable,depth⟩ := inherited
  have current := Nat.find_spec stable.1
  change Nat.find stable.1 = 1 at depth
  rw [depth] at current
  exact deep_core_no_first coreOrder inside
    (current.1.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr coreIso 1)))

private theorem transferMarkedIrreducibility {A B : Type*} [PartialOrder A] [PartialOrder B]
    (e : A ≃o B) {a : A} {b : B} (matched : e a = b)
    (irreducible : NoSameColorBeat (· = b)) : NoSameColorBeat (· = a) := by
  apply (noSameColorBeat_mark_iff a).mpr
  intro y d away other dominated
  have yaway : e y ≠ b := fun bad => away (e.injective (bad.trans matched.symm))
  have daway : e d ≠ b := fun bad => other (e.injective (bad.trans matched.symm))
  apply (noSameColorBeat_mark_iff b).mp irreducible (e y) (e d) yaway daway
  rcases dominated with ⟨less,least⟩ | ⟨less,greatest⟩
  · refine Or.inl ⟨e.strictMono less,fun z higher => ?_⟩
    have step := least (e.symm z) (by simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono higher)
    simpa only [OrderIso.apply_symm_apply] using e.monotone step
  · refine Or.inr ⟨e.strictMono less,fun z lower => ?_⟩
    have step := greatest (e.symm z) (by simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono lower)
    simpa only [OrderIso.apply_symm_apply] using e.monotone step

private theorem weak_of_row_profile {r : Rows} (ord : StrictOrder 13 r) (mark : Fin 13)
    (profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark) 8 1 7 1) :
    IsWeakPoint (show CategoryOrder ord from mark) := by
  obtain ⟨_,_,_,h⟩ := profile
  exact (MarkedOrder.WeakDeletionProfiles.holds (M := MarkedOrder.ofRows ord mark)
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13))) h).1
theorem actual_eight_seven_oneBeat_source_in_scanned_marked_rows (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ raw model : Rows, model ∈ Quotient.canonicalCores ∧ model ∉ deepCoreRows ∧
      ∃ mark : Fin 12, raw ∈ scannedMarkedRows model mark ∧
        ∃ ord : StrictOrder 13 raw, ∃ labels : CategoryOrder ord ≃o M.Point,
          labels mark.castSucc = M.mark := by
  classical
  obtain ⟨model,listed,coreOrder,coreIso,mark,desc,legal,anchored,ord,labels,pin,_⟩ :=
    actual_eight_seven_over_a_canonical_twelve_core M size profile irreducible point beat core
  let L := MarkedOrder.ofRows ord mark.castSucc
  letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
  have matched : labels.symm M.mark = L.mark := by
    rw [← pin]
    exact labels.symm_apply_apply (show CategoryOrder ord from mark.castSucc)
  have localProfile := MarkedOrder.HasAtlasProfile.of_orderIso (M := M) (N := L) labels.symm matched profile
  refine ⟨appendDownUp 12 model desc,model,listed,
    shallow_source_rules_out_deep_beat_core M profile beat coreOrder coreIso,mark,?_,ord,labels,pin⟩
  exact actual_anchored_row_in_scan coreOrder mark desc legal anchored ord (weak_of_row_profile ord mark.castSucc localProfile)
    (marked_profile_eight_seven_mark_nonbeat L localProfile)
    (transferMarkedIrreducibility labels pin irreducible)

#print axioms shallow_source_rules_out_deep_beat_core
#print axioms actual_eight_seven_oneBeat_source_in_scanned_marked_rows

end ThirteenNoBeatLayout.OneBeatCore
