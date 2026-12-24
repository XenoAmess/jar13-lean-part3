module

public import FiniteTopologyR865OriginalLowTargetSupport
public import FiniteTopologyLSMarkedPaddingProfileSound

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets

open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 95000

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : Fintype (CategoryOrder h) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : DecidableEq (CategoryOrder h) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem packMarkedProfile {n a i b j : Nat} {r q : Rows}
    (source : StrictOrder (n+1) r) (target : StrictOrder n q) (mark : Fin (n+1))
    (different : (a,i) ≠ (b,j)) (base : CategoryOrder target)
    (paths : ∀ y, (comparabilitySetoid (CategoryOrder target)).r y base)
    (weakChecked : greedyWeakCheck r (List.range (n+1)) mark.val = true)
    (same : ∀ x y : Fin n, labelLE r (mark.succAbove x) (mark.succAbove y) ↔ labelLE q x y)
    (before : OrderCategoryDepthAt (CategoryOrder source) 2 2 a i)
    (after : OrderCategoryDepthAt (CategoryOrder target) 2 2 b j) :
    HasAtlasProfile (ofRows source mark) a i b j := by
  let P := CategoryOrder source
  let x : P := mark
  have point : IsWeakPoint x := (weakWithin_iff_isWeakPoint source x).mp
    ((greedyWeakCheck_iff source List.nodup_range (fun _ => List.mem_range.mp) mark.val).mp weakChecked)
  let e := deleteMarkOrderIso source target mark same
  have connected : orderComponentCount P = 1 :=
    ((orderComponentCount_delete_weakPoint x point).symm.trans
      (orderComponentCount_congr e).symm).trans (orderComponentCount_eq_one_of_connected base paths)
  letI : Finite (ofRows source mark).Point := inferInstanceAs (Finite (Fin (n+1)))
  letI : Fintype (ofRows source mark).Point := inferInstanceAs (Fintype (Fin (n+1)))
  letI : DecidableEq (ofRows source mark).Point := inferInstanceAs (DecidableEq (Fin (n+1)))
  letI : Fintype {z : (ofRows source mark).Point // z ≠ (ofRows source mark).mark} :=
    inferInstanceAs (Fintype {z : Fin (n+1) // z ≠ mark})
  exact ⟨different, inferInstance, connected,
    ⟨inferInstance, inferInstance, point, before, after.of_orderIso e.symm⟩⟩


/-- A labelled extension with the old mark and a checked same-colour
beat reduction carries the exact predecessor profile. -/
theorem endpoint_of_padded {m extra a i b j : Nat} {seed rows : Rows}
    (order : StrictOrder m seed) (mark : Fin m)
    (listed : rows ∈ markedPaddingRows seed mark extra) (card : m + extra = 13)
    (actual : HasAtlasProfile (ofRows order mark) a i b j) :
    ConnectedWeakTwoNonDiagonalProfileAt 13 a i b j := by
  obtain ⟨full, preserved⟩ := markedPaddingRows_sound order mark listed
  obtain ⟨changed, _, connected, profile⟩ := actual
  obtain ⟨ends, components⟩ := preserved 2 2 a i 2 2 b j
  have size : Nat.card (ofRows full (retainedLabel mark extra)).Point = 13 :=
    (Nat.card_fin (m + extra)).trans card
  exact endpoint_of_marked_profile size
    ⟨changed, inferInstanceAs (Finite (Fin (m + extra))), components.trans connected, ends.mpr profile⟩

#print axioms packMarkedProfile
#print axioms endpoint_of_padded

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
