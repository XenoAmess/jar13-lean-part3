module

public import ThirteenOneBeatAnchoredScanner
public import FiniteTopologyR865OriginalOneBeatTargetFloor
public import FiniteTopologyR865OriginalVertexDeletionRows
public import FiniteTopologyModernMarkedProfile
public import ThirteenShallowEightSevenDenseNegative

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore WeakDeletionAddFiveTargetFloor WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_of_fixed_anchor_slices {α : Type*} (xs : List α) (p : α → Bool) (width count : Nat)
    (tail : ((xs.drop (width * count)).all p) = true)
    (slices : ∀ i : Fin count, ((xs.drop (width * i.val)).take width).all p = true) :
    xs.all p = true := by
  induction count with
  | zero => simpa using tail
  | succ count ih =>
    have previous : ((xs.drop (width * count)).all p) = true := by
      have atFinal : (((xs.drop (width * count)).drop width).all p) = true := by
        rw [List.drop_drop, ← Nat.mul_succ]
        exact tail
      have early : (((xs.drop (width * count)).take width).all p) = true :=
        slices ⟨count, Nat.lt_succ_self count⟩
      have combined := Bool.and_eq_true_iff.mpr ⟨early, atFinal⟩
      rw [← List.all_append, List.take_append_drop] at combined
      exact combined
    exact ih previous (fun i => slices ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self count)⟩)

#print axioms all_of_fixed_anchor_slices

def anchoredFloorFiveCheck (r : Rows) (mark : Fin 12) (d : DownUpDescriptor) : Bool :=
  let source := appendDownUp 12 r d
  !passesWeakAnchorFilter source mark.castSucc ||
    targetFloorCheck 12 5 (vertexDeletionRows source mark.castSucc)

theorem anchoredFloorFiveCheck_sound {r : Rows} {mark : Fin 12} {d : DownUpDescriptor}
    (order : StrictOrder 13 (appendDownUp 12 r d))
    {i b j : Nat} (actual : HasAtlasProfile (ofRows order mark.castSucc) 8 i b j)
    (nonbeat : ¬ (UpBeat (ofRows order mark.castSucc).mark ∨ DownBeat (ofRows order mark.castSucc).mark))
    (irreducible : NoSameColorBeat (fun x => x = (ofRows order mark.castSucc).mark))
    (checked : anchoredFloorFiveCheck r mark d = true) : 5 ≤ b := by
  obtain ⟨_,_,_,endpoints⟩ := actual
  have data := WeakDeletionProfiles.holds (M := ofRows order mark.castSucc)
    (finite := inferInstanceAs (Fintype (Fin 13)))
    (equal := inferInstanceAs (DecidableEq (Fin 13))) endpoints
  have filtered := passesWeakAnchorFilter_of_actual order mark.castSucc data.1 nonbeat irreducible
  have target : targetFloorCheck 12 5 (vertexDeletionRows (appendDownUp 12 r d) mark.castSucc) = true := by
    simpa only [anchoredFloorFiveCheck,filtered,Bool.not_true,Bool.false_or] using checked
  let survivor := vertexDeletionRows_strictOrder order mark.castSucc
  let labels := deleteMarkOrderIso order survivor mark.castSucc (by
    intro a b
    simp only [FiniteTopology.WeakTwoBlockDrop.labelLE]
    rw [vertexDeletionRows_strict]
    exact or_congr Fin.succAbove_right_injective.eq_iff Iff.rfl)
  exact targetFloorCheck_sound survivor target
    (data.2.2.1.1.of_homotopyEquiv (lowerSetHomeomorph labels).toHomotopyEquiv)

#print axioms anchoredFloorFiveCheck_sound

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
