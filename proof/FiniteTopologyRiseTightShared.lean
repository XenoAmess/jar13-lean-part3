module

public import FiniteTopologyRiseTightTips

@[expose] public section

namespace FiniteTopology.RiseTight
open Set Topology ContinuousMap ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {P : Type u} [PartialOrder P] [Finite P] {x : P}
variable {C : Type v} [PartialOrder C]

/-- If two maximal vertices share exactly one middle predecessor,
a categorical chart upstairs induces a categorical pair downstairs.
The numbers of minima and maxima are unrestricted. -/
theorem one_shared_transfer [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (few : (middle C).card ≤ 3)
    {a b m : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (mm : IsMiddle m) (ma : m < a) (mb : m < b)
    (only : ∀ {z : C}, IsMiddle z → z < a → z < b → z = m)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) (cat : IsCategoricalOpen U) :
    IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  by_cases all : ∀ z : C, z ≤ a → z ≤ b → z ≤ m
  · exact categorical_lower_subtype_of_contractible {z : C | z ≤ a ∨ z ≤ b}
      (fun _ _ l mem => mem.imp l.trans l.trans)
      (contractible_pair_union_of_greatest_common_lower ma.le mb.le all)
  obtain ⟨r,miss⟩ := not_forall.mp all
  obtain ⟨ra,gap⟩ := not_imp.mp miss
  obtain ⟨rb,rm'⟩ := not_imp.mp gap
  obtain ⟨rm,⟨i,ri,ia⟩,⟨j,rj,jb⟩⟩ :=
    outside_pair d weak am bm ab ma mb only ha hb cat ra rb rm'
  have im : IsMiddle i := ⟨fun h => h.not_lt ri,fun h => h.not_lt ia⟩
  have jm : IsMiddle j := ⟨fun h => h.not_lt rj,fun h => h.not_lt jb⟩
  have mi : m ≠ i := fun g => rm' (ri.le.trans g.ge)
  have mj : m ≠ j := fun g => rm' (rj.le.trans g.ge)
  have notIB : ¬ i ≤ b := fun h => mi (only im ia
    (lt_of_le_of_ne h (fun g => im.2 (g.symm ▸ bm)))).symm
  have notJA : ¬ j ≤ a := fun h => mj (only jm
    (lt_of_le_of_ne h (fun g => jm.2 (g.symm ▸ am))) jb).symm
  have ij : i ≠ j := fun g => notIB (g.le.trans jb.le)
  have mids {z : C} (zm : IsMiddle z) : z = m ∨ z = i ∨ z = j :=
    one_of_three_middle few mm im jm mi mj ij zm
  have onA {z : C} (zm : IsMiddle z) (za : z < a) : z = m ∨ z = i :=
    (mids zm).imp_right fun e => e.resolve_right fun g => notJA (g.ge.trans za.le)
  have onB {z : C} (zm : IsMiddle z) (zb : z < b) : z = m ∨ z = j :=
    (mids zm).imp_right fun e => e.resolve_left fun g => notIB (g.ge.trans zb.le)
  have exterior (z : C) (za : z ≤ a) (zb : z ≤ b) (miss : ¬ z ≤ m) :
      IsMin z ∧ z ≤ i ∧ z ≤ j := by
    obtain ⟨zm,⟨u,zu,ua⟩,⟨v,zv,vb⟩⟩ :=
      outside_pair d weak am bm ab ma mb only ha hb cat za zb miss
    have ui := (onA ⟨fun h => h.not_lt zu,fun h => h.not_lt ua⟩ ua).resolve_left
      fun g => miss (zu.le.trans g.le)
    have vj := (onB ⟨fun h => h.not_lt zv,fun h => h.not_lt vb⟩ vb).resolve_left
      fun g => miss (zv.le.trans g.le)
    exact ⟨zm,zu.le.trans ui.le,zv.le.trans vj.le⟩
  obtain ⟨p,pm,pi⟩ := tip_meet d weak am ab ma mb ra rb rm' onA ha hb cat
  obtain ⟨q,qm,qj⟩ := tip_meet d weak bm ab.symm mb ma rb ra rm' onB hb ha cat
  obtain ⟨t,it,jt⟩ := common_tip d weak mids ma mb ia jb notIB rm ri rj rm' ha hb cat
  by_contra denied
  have low (z : C) (zi : z ≤ i) (zj : z ≤ j) (zm : z ≤ m) : False :=
    denied (deform_central ma.le mb.le ia.le jb.le it jt exterior zm zi qm qj (.inl zj))
  have top (z : C) (iz : i < z) (jz : j < z) (mz : m < z) : False :=
    denied (deform_central ma.le mb.le ia.le jb.le iz.le jz.le exterior pm pi qm qj (.inr mz.le))
  have anti {u v : C} (um : IsMiddle u) (vm : IsMiddle v) : ¬ u < v := by
    rcases mids um with e|e|e <;> rcases mids vm with f|f|f <;> rw [e,f]
    · exact lt_irrefl _
    · exact fun h => low q (qm.trans h.le) qj qm
    · exact fun h => low p pi (pm.trans h.le) pm
    · exact fun h => notIB (h.le.trans mb.le)
    · exact lt_irrefl _
    · exact fun h => notIB (h.le.trans jb.le)
    · exact fun h => notJA (h.le.trans ma.le)
    · exact fun h => notJA (h.le.trans ia.le)
    exact lt_irrefl _
  exact split_obstruction d weak mm im jm mj ij mids anti
    (fun z zi zj zm => low z zi.le zj.le zm.le) top ri rj ma mb ia notIB jb ha hb cat

theorem one_shared_separation [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (few : (middle C).card ≤ 3)
    (tight : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b m : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (mm : IsMiddle m) (ma : m < a) (mb : m < b)
    (only : ∀ {z : C}, IsMiddle z → z < a → z < b → z = m)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  intro cat
  have pair := one_shared_transfer d weak few am bm ab mm ma mb only ha hb cat
  have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair am bm ab pair
  have pos : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a,mem_maxima.mpr am⟩
  exact tight.2 _ (by omega) cover

#print axioms one_shared_transfer
#print axioms one_shared_separation
end FiniteTopology.RiseTight
