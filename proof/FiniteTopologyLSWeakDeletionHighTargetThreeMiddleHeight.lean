module

public import FiniteTopology
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure

@[expose] public section

namespace FiniteTopology

open ObstructionStructure


universe u

theorem no_middle_chain_of_at_most_three_minima_and_middle
    {C : Type u} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 3)
    {i j k : C} (im : IsMiddle i) (jm : IsMiddle j) (km : IsMiddle k)
    (ij : i < j) (jk : j < k) : False := by
  classical
  have threeC {f : Finset C} (small : f.card ≤ 3) {x y z : C}
      (hx : x ∈ f) (hy : y ∈ f) (hz : z ∈ f) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      ∀ w ∈ f, w = x ∨ w = y ∨ w = z := by
    have sub : ({x,y,z} : Finset C) ⊆ f := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have size : ({x,y,z} : Finset C).card = 3 := by simp [xy, xz, yz]
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    intro w hw
    rw [← eq] at hw
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
  have allMiddle {z : C} (zm : IsMiddle z) : z = i ∨ z = j ∨ z = k :=
    threeC fewMiddle (mem_middle.mpr im) (mem_middle.mpr jm) (mem_middle.mpr km)
      ij.ne (ij.trans jk).ne jk.ne z (mem_middle.mpr zm)
  obtain ⟨p,q,pq,pm,qm,pi,qi⟩ := exists_two_minima_below core im.1
  obtain ⟨r, rj, ri⟩ : ∃ r : C, r < j ∧ ¬ r ≤ i := by
    by_contra! greatest
    exact (core j).2 ⟨i,ij,greatest⟩
  have rm : IsMin r := by
    by_contra notMin
    rcases allMiddle ⟨notMin, fun h => h.not_lt rj⟩ with eq | eq | eq
    · exact ri eq.le
    · exact lt_irrefl _ (eq ▸ rj)
    · exact asymm jk (eq ▸ rj)
  have allBelowJ {z : C} (zm : IsMin z) : z ≤ j := by
    have allMin := threeC fewMinima (mem_minima.mpr pm) (mem_minima.mpr qm)
      (mem_minima.mpr rm) pq (fun eq => ri (eq ▸ pi.le)) (fun eq => ri (eq ▸ qi.le))
    rcases allMin z (mem_minima.mpr zm) with eq | eq | eq
    · exact eq.symm ▸ (pi.trans ij).le
    · exact eq.symm ▸ (qi.trans ij).le
    · exact eq.symm ▸ rj.le
  refine (core k).2 ⟨j,jk,fun z zk => ?_⟩
  by_cases zm : IsMin z
  · exact allBelowJ zm
  rcases allMiddle ⟨zm, fun h => h.not_lt zk⟩ with eq | eq | eq
  · exact eq.symm ▸ ij.le
  · exact eq.le
  · exact (lt_irrefl _ (eq ▸ zk)).elim

end FiniteTopology
