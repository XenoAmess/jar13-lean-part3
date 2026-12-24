module

public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumPeakAttachment
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout

open Topology ObstructionStructure

set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem all_mark_incident_peaks_share_outside (g : FourMinimumLayout P) (clean : NoBeat P)
    {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (peaks : (maxima P).card = 6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (noBoth : ∀ a : Fin 6, g.low i < g.peak a → ¬ (g.low 2 ≤ g.peak a ∧ g.low 3 ≤ g.peak a)) :
    ∃ j : Fin 4, (j=2 ∨ j=3) ∧ ∀ a, g.low i < g.peak a → g.low j ≤ g.peak a := by
  classical
  let Q := g.UpperOfCorner i
  letI : ContractibleSpace (WithUpperSet Q) := contractible
  have outside (a : Fin 6) (present : g.low i < g.peak a) :
      g.low 2 ≤ g.peak a ∨ g.low 3 ≤ g.peak a := by
    obtain ⟨k, mid⟩ := g.corner_peak_attaches corner contractible present
    exact g.outside_incident_of_middle_incident clean corner contractible peaks before mid
  have inherit {a b : Fin 6} {k : Fin 3} (aMid : g.mid k < g.peak a) (bMid : g.mid k < g.peak b)
      (left : g.low 2 ≤ g.peak a) : g.low 2 ≤ g.peak b := by
    by_contra right
    have aUp := (g.corner_below_mid corner k).trans aMid
    have bUp := (g.corner_below_mid corner k).trans bMid
    have diff : a≠b := fun eq => right (eq ▸ left)
    have noA3 : ¬ g.low 3 ≤ g.peak a := fun e => noBoth a aUp ⟨left,e⟩
    have meet := g.common_contractible_of_shared_mid_without_common_outside corner contractible
      diff aMid bMid (by
        intro l l0 l1 both
        fin_cases l
        · exact l0 rfl
        · exact l1 rfl
        · exact right both.2
        · exact noA3 both.1)
    have reduced := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair (g.peak_max a) (g.peak_max b)
      (fun eq => diff (g.peak_injective eq)) (contractible_pair_union_of_contractible_common_lower meet)
    rw [peaks] at reduced
    exact before.2 5 (by decide) reduced
  let Z : Set (WithUpperSet Q) := {u | ∃ a : Fin 6, u.ofUpperSet.val ≤ g.peak a ∧ g.low 2 ≤ g.peak a}
  have upClosed : IsUpperSet Z := by
    intro u v relation hu
    obtain ⟨a,belowCap,hasZ⟩ := hu
    change u.ofUpperSet.val ≤ v.ofUpperSet.val at relation
    rcases lt_or_eq_of_le relation with lt | eq
    · have asMid : ∃ k, u.ofUpperSet.val=g.mid k := by
        rcases g.above_corner_is_mid_or_peak u.ofUpperSet.property with mid | ⟨h,eqH⟩
        · exact mid
        · have maximal : IsMax u.ofUpperSet.val := eqH.symm ▸ g.peak_max h
          exact (lt.not_ge (maximal lt.le)).elim
      obtain ⟨k, mid⟩ := asMid
      have extendingStrict : g.mid k < g.peak a :=
        lt_of_le_of_ne (mid ▸ belowCap) (fun eq => g.peak_ne_mid a k eq.symm)
      have strict : g.mid k < v.ofUpperSet.val := mid ▸ lt
      obtain ⟨b,cap⟩ := g.above_mid_is_peak strict
      exact ⟨b,cap.le,inherit extendingStrict (cap ▸ strict) hasZ⟩
    · exact ⟨a,eq ▸ belowCap,hasZ⟩
  have downClosed : IsLowerSet Z := by
    intro v u relation hv
    obtain ⟨a,belowCap,hasZ⟩ := hv
    change u.ofUpperSet.val ≤ v.ofUpperSet.val at relation
    exact ⟨a,relation.trans belowCap,hasZ⟩
  have openZ : IsOpen Z := IsUpperSet.isOpen_iff_isUpperSet.mpr upClosed
  have openComp : IsOpen Zᶜ := IsUpperSet.isOpen_iff_isUpperSet.mpr fun u v uv inComp => by
    intro hv
    exact inComp (downClosed uv hv)
  by_cases nonempty : Z.Nonempty
  · have universal := IsClopen.eq_univ ⟨isOpen_compl_iff.mp openComp,openZ⟩ nonempty
    refine ⟨2,Or.inl rfl,?_⟩
    intro a present
    let u : Q := ⟨g.peak a,present⟩
    have inside : WithUpperSet.toUpperSet u ∈ Z := universal.symm ▸ Set.mem_univ _
    obtain ⟨b,below,above⟩ := inside
    have eq : g.peak a = g.peak b := le_antisymm below (g.peak_max a below)
    exact eq.symm ▸ above
  · refine ⟨3,Or.inr rfl,?_⟩
    intro a present
    refine (outside a present).resolve_left ?_
    intro z
    let u : Q := ⟨g.peak a,present⟩
    exact nonempty ⟨WithUpperSet.toUpperSet u,⟨a,le_rfl,z⟩⟩

#print axioms all_mark_incident_peaks_share_outside

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout