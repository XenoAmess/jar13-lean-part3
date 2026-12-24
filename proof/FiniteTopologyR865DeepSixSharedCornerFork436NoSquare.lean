module

public import FiniteTopologyR865DeepSixSharedCornerFork436Layout

import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout

open Topology ObstructionStructure

set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

variable {P : Type*} [PartialOrder P]

theorem peak_above_both_fork_feet_has_top_middle (g : Fork436Layout P)
    {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperCorner i)))
    (a : Fin 6) (above0 : g.mid 0 < g.peak a) (above1 : g.mid 1 < g.peak a) :
    g.mid 2 ≤ g.peak a := by
  classical
  by_contra missing
  let Q := g.UpperCorner i
  let K := CategoryOrder squareOrder
  let first : Q := ⟨g.mid 0,g.corners_below_mid corner 0⟩
  let second : Q := ⟨g.mid 1,g.corners_below_mid corner 1⟩
  let top : Q := ⟨g.mid 2,g.corners_below_mid corner 2⟩
  let cap : Q := ⟨g.peak a,(g.corners_below_mid corner 0).trans above0⟩
  let vertices (j : Fin 4) : Q := if j=0 then first else if j=1 then second else if j=2 then top else cap
  have span : ∀ j k : K, j.val < 2 → 2 ≤ k.val → vertices j ≤ vertices k := by
    intro j k small large
    have left : j.val=0 ∨ j.val=1 := by omega
    have right : k.val=2 ∨ k.val=3 := by have := k.isLt; omega
    have rel0 : first ≤ top := (g.strict_mid_below_mid.mpr ⟨rfl,Or.inl rfl⟩).le
    have rel1 : second ≤ top := (g.strict_mid_below_mid.mpr ⟨rfl,Or.inr rfl⟩).le
    have toCap0 : first ≤ cap := above0.le
    have toCap1 : second ≤ cap := above1.le
    rcases left with low | low <;> rcases right with high | high
    · have jEq : j=(0:Fin 4) := Fin.ext low
      have kEq : k=(2:Fin 4) := Fin.ext high
      simpa [vertices,jEq,kEq,show (2:Fin 4)≠0 from by decide,show (2:Fin 4)≠1 from by decide] using rel0
    · have jEq : j=(0:Fin 4) := Fin.ext low
      have kEq : k=(3:Fin 4) := Fin.ext high
      simpa [vertices,jEq,kEq,show (3:Fin 4)≠0 from by decide,show (3:Fin 4)≠1 from by decide,
        show (3:Fin 4)≠2 from by decide] using toCap0
    · have jEq : j=(1:Fin 4) := Fin.ext low
      have kEq : k=(2:Fin 4) := Fin.ext high
      simpa [vertices,jEq,kEq,show (1:Fin 4)≠0 from by decide,show (2:Fin 4)≠0 from by decide,
        show (2:Fin 4)≠1 from by decide] using rel1
    · have jEq : j=(1:Fin 4) := Fin.ext low
      have kEq : k=(3:Fin 4) := Fin.ext high
      simpa [vertices,jEq,kEq,show (1:Fin 4)≠0 from by decide,show (3:Fin 4)≠0 from by decide,
        show (3:Fin 4)≠1 from by decide,show (3:Fin 4)≠2 from by decide] using toCap1
  let into : K →o Q := ⟨vertices, by
    intro j k le
    rcases (square_order_iff j k).mp le with rfl | ⟨small,large⟩
    · exact le_rfl
    · exact span j k small large⟩
  let tipCode (b : Fin 6) : Fin 4 :=
    if g.mid 2 ≤ g.peak b then 2 else if g.mid 0 ≤ g.peak b then
      if g.mid 1 ≤ g.peak b then 3 else 0
    else 1
  let midCode (b : Fin 3) : Fin 4 := ⟨b.val,b.isLt.trans (by decide)⟩
  let label (q : P) : Fin 4 :=
    match g.point.symm q with
    | .inl _ => 0
    | .inr (.inl j) => midCode j
    | .inr (.inr j) => tipCode j
  have labelMid (a : Fin 3) : label (g.mid a)=midCode a := by simp only [label,Equiv.symm_apply_apply]
  have labelPeak (a : Fin 6) : label (g.peak a)=tipCode a := by simp only [label,Equiv.symm_apply_apply]
  have respects (b : Fin 6) (j : Fin 3) (below : g.mid j < g.peak b) :
      (show K from midCode j) ≤ (show K from tipCode b) := by
    apply (square_order_iff _ _).mpr
    fin_cases j
    · have firstHere : g.mid (0 : Fin 3) ≤ g.peak b := below.le
      by_cases topHere : g.mid 2 ≤ g.peak b
      · exact Or.inr ⟨by decide,by simp [tipCode,topHere]⟩
      · by_cases secondHere : g.mid 1 ≤ g.peak b
        · exact Or.inr ⟨by decide,by simp [tipCode,topHere,firstHere,secondHere]⟩
        · apply Or.inl
          change (0 : Fin 4) = tipCode b
          simp [tipCode,topHere,firstHere,secondHere]
    · have secondHere : g.mid (1 : Fin 3) ≤ g.peak b := below.le
      by_cases topHere : g.mid 2 ≤ g.peak b
      · exact Or.inr ⟨by decide,by simp [tipCode,topHere]⟩
      · by_cases firstHere : g.mid 0 ≤ g.peak b
        · exact Or.inr ⟨by decide,by simp [tipCode,topHere,firstHere,secondHere]⟩
        · apply Or.inl
          change (1 : Fin 4) = tipCode b
          simp [tipCode,topHere,firstHere]
    · have topHere : g.mid (2 : Fin 3) ≤ g.peak b := below.le
      apply Or.inl
      change (2 : Fin 4) = tipCode b
      simp [tipCode,topHere]
  let back : Q →o K := ⟨fun q => label q.val, by
    intro p q le
    change (show K from label p.val) ≤ (show K from label q.val)
    rcases lt_or_eq_of_le le with lt | rfl
    · have edge : p.val < q.val := lt
      rcases g.above_corner_roles p.property with ⟨x,xMid⟩ | ⟨x,xPeak⟩
      · rw [xMid,labelMid]
        rcases g.above_corner_roles q.property with ⟨y,yMid⟩ | ⟨y,yPeak⟩
        · have midLt : g.mid x < g.mid y := xMid ▸ yMid ▸ edge
          obtain ⟨rfl,h⟩ := g.strict_mid_below_mid.mp midLt
          rw [yMid,labelMid]
          apply (square_order_iff _ _).mpr
          exact Or.inr ⟨by rcases h with rfl | rfl <;> decide,by decide⟩
        · rw [yPeak,labelPeak]
          exact respects y x (xMid ▸ yPeak ▸ edge)
      · have impossible : g.peak x < q.val := xPeak ▸ edge
        exact (impossible.not_ge (g.peak_max x impossible.le)).elim
    · exact le_rfl⟩
  have back_into (j : K) : back (into j)=j := by
    change label (vertices j).val = (show Fin 4 from j)
    have code : ∀ v : Fin 4, label (vertices v).val=v := by
      intro v
      fin_cases v
      · change label (g.mid 0) = (0:Fin 4)
        rw [labelMid]; rfl
      · change label (g.mid 1) = (1:Fin 4)
        rw [labelMid]; rfl
      · change label (g.mid 2) = (2:Fin 4)
        rw [labelMid]; rfl
      · change label (g.peak a) = (3:Fin 4)
        rw [labelPeak]; simp [tipCode,missing,above0.le,above1.le]
    exact code j
  exact square_not_contractible (upper_contractible_of_order_retract into back back_into contractible)

#print axioms peak_above_both_fork_feet_has_top_middle

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout