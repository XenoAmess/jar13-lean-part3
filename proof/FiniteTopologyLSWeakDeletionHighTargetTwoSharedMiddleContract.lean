module

public import FiniteTopology
public import FiniteTopologyFacePoset
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddle
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

theorem contractible_common_of_two_shared_middle_one_shared_minimum
    {C : Type v} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (fewMinima : (minima C).card ≤ 3)
    {i j a b p : C} (im : IsMiddle i) (jm : IsMiddle j)
    (only : ∀ z, IsMiddle z → z ≤ a → z ≤ b → z = i ∨ z = j)
    (am : IsMax a) (ab : a ≠ b)
    (ia : i < a) (ib : i < b) (ja : j < a) (jb : j < b)
    (pm : IsMin p) (pi : p < i) (pj : p < j)
    (unique : ∀ u, IsMin u → u < i → u < j → u = p) :
    ContractibleSpace (WithLowerSet {z : C // z ≤ a ∧ z ≤ b}) := by
  classical
  have getApart {z : C} (zm : IsMiddle z) :
      ∃ u, IsMin u ∧ u < z ∧ u ≠ p := by
    obtain ⟨l, r, lr, lm, rm, lz, rz⟩ := exists_two_minima_below core zm.1
    by_cases lp : l = p
    · exact ⟨r, rm, rz, fun rp => lr (lp.trans rp.symm)⟩
    · exact ⟨l, lm, lz, lp⟩
  obtain ⟨u, um, ui, up⟩ := getApart im
  obtain ⟨v, vm, vj, vp⟩ := getApart jm
  have notUJ : ¬ u < j := fun uj => up (unique u um ui uj)
  have notVI : ¬ v < i := fun vi => vp (unique v vm vi vj)
  have uv : u ≠ v := fun same => notUJ (same.symm ▸ vj)
  have vu : v ≠ u := uv.symm
  have iu : i ≠ u := fun eq => im.1 (eq.symm ▸ um)
  have iv : i ≠ v := fun eq => im.1 (eq.symm ▸ vm)
  have ju : j ≠ u := fun eq => jm.1 (eq.symm ▸ um)
  have jv : j ≠ v := fun eq => jm.1 (eq.symm ▸ vm)
  let D := {z : C // z ≤ a ∧ z ≤ b}
  let pD : D := ⟨p, ⟨(pi.trans ia).le, (pi.trans ib).le⟩⟩
  let iD : D := ⟨i, ⟨ia.le, ib.le⟩⟩
  let jD : D := ⟨j, ⟨ja.le, jb.le⟩⟩
  have strictBelow (z : D) : z.val < a :=
    lt_of_le_of_ne z.property.1 (fun eq => ab (le_antisymm (eq ▸ z.property.2) (am (eq ▸ z.property.2))))
  have atMaxFrom (z : D) (notMin : ¬ IsMin z.val) : z = iD ∨ z = jD := by
    exact (only z.val ⟨notMin, fun m => m.not_lt (strictBelow z)⟩ z.property.1 z.property.2).imp
      Subtype.ext Subtype.ext
  let grow (z : D) : D := if z.val = u then iD else if z.val = v then jD else z
  have raise (z : D) : z ≤ grow z := by
    by_cases zu : z.val = u
    · simp [grow, zu]
      exact show z.val ≤ i from zu.symm ▸ ui.le
    by_cases zv : z.val = v
    · simp [grow, zu, zv, vu]
      exact show z.val ≤ j from zv.symm ▸ vj.le
    · simp [grow, zu, zv]
  let f : D →o D := ⟨grow, by
    intro y z yz
    rcases lt_or_eq_of_le yz with strict | rfl
    · have zNotMin : ¬ IsMin z.val := fun m => m.not_lt (show y.val < z.val from strict)
      by_cases yu : y.val = u
      · rcases atMaxFrom z zNotMin with zi | zj
        · rw [zi]
          simp [grow, yu, iD, iu, iv]
        · have zj' : z.val = j := congrArg Subtype.val zj
          have bad := (lt_of_le_of_lt yu.symm.le (show y.val < z.val from strict)).trans_le zj'.le
          exact (notUJ bad).elim
      by_cases yv : y.val = v
      · rcases atMaxFrom z zNotMin with zi | zj
        · have zi' : z.val = i := congrArg Subtype.val zi
          have bad := (lt_of_le_of_lt yv.symm.le (show y.val < z.val from strict)).trans_le zi'.le
          exact (notVI bad).elim
        · rw [zj]
          simp [grow, yu, yv, jD, ju, jv, vu]
      · simpa only [grow, if_neg yu, if_neg yv] using yz.trans (raise z)
    · exact le_rfl⟩
  have center (z : D) : pD ≤ grow z := by
    by_cases zm : IsMin z.val
    · rcases one_of_three_minima fewMinima pm um vm zm up.symm vp.symm uv with zp | zu | zv
      · rw [show z = pD from Subtype.ext zp]
        simp [grow, pD, up.symm, vp.symm]
      · simp [grow, zu]
        exact pi.le
      · have ne : z.val ≠ u := fun eq => uv (eq.symm.trans zv)
        simp [grow, zv, ne, vu]
        exact pj.le
    · rcases atMaxFrom z zm with zi | zj
      · rw [zi]
        simp [grow, iD, iu, iv]
        exact pi.le
      · rw [zj]
        simp [grow, jD, ju, jv]
        exact pj.le
  have upHom := lowerSet_homotopic_of_pointwise_le (OrderHom.id : D →o D) f raise
  have downHom := lowerSet_homotopic_of_pointwise_le (OrderHom.const D pD) f center
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨WithLowerSet.toLowerSet pD, by
    simpa only [WithLowerSet.map_id] using! upHom.trans downHom.symm⟩

end FiniteTopology
