module

public import ThirteenShallowEightSevenExclusions
public import FiniteTopologyModernSharpDropProof
public import ThirteenShallowEightSevenOrdinaryLower

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open FiniteTopology Topology FiniteTopology.WeakTwoBlockDrop
open FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
open ThirteenShallowEightSeven (ordinary_lower_of_cycle_bank beatDeleteProfile no_first_cover_of_strict_edge_count)

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace ExistingFirstBarrierN12I14

open ThirteenShallowEightSeven.Exclusions.N12I14

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.TwelveCore1.rows14)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  by_contra! atMost
  have stable := p1.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p1.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN12I14

namespace ExistingFirstBarrierN12I15

open ThirteenShallowEightSeven.Exclusions.N12I15

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.TwelveCore1.rows15)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  by_contra! atMost
  have stable := p1.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p1.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN12I15

namespace ExistingFirstBarrierN12I16

open ThirteenShallowEightSeven.Exclusions.N12I16

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.TwelveCore2.rows16)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  by_contra! atMost
  have stable := p1.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p1.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN12I16

namespace ExistingFirstBarrierN12I17

open ThirteenShallowEightSeven.Exclusions.N12I17

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.TwelveCore2.rows17)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  by_contra! atMost
  have stable := p1.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p1.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN12I17

namespace ExistingFirstBarrierN12I34

open ThirteenShallowEightSeven.Exclusions.N12I34

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.TwelveCore4.rows34)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  by_contra! atMost
  have stable := p1.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p1.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN12I34

namespace ExistingFirstBarrierN12I39

open ThirteenShallowEightSeven.Exclusions.N12I39

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.TwelveCore4.rows39)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  by_contra! atMost
  have stable := p1.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p1.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN12I39

namespace ExistingFirstBarrierN12I43

open ThirteenShallowEightSeven.Exclusions.N12I43

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.TwelveCore5.rows43)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  by_contra! atMost
  have stable := p1.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p1.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN12I43

namespace ExistingFirstBarrierN12I48

open ThirteenShallowEightSeven.Exclusions.N12I48

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.TwelveCore6.rows48)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  by_contra! atMost
  have stable := p1.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p1.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN12I48

namespace ExistingFirstBarrierN13I23

open ThirteenShallowEightSeven.Exclusions.N13I23

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.ThirteenCore2.rows23)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  have p2 := beatDeleteProfile order1 order2 3
    (by decide +kernel) (by decide +kernel) p1
  by_contra! atMost
  have stable := p2.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p2.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN13I23

namespace ExistingFirstBarrierN13I32

open ThirteenShallowEightSeven.Exclusions.N13I32

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.ThirteenCore4.rows32)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  have p2 := beatDeleteProfile order1 order2 3
    (by decide +kernel) (by decide +kernel) p1
  by_contra! atMost
  have stable := p2.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p2.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN13I32

namespace ExistingFirstBarrierN13I42

open ThirteenShallowEightSeven.Exclusions.N13I42

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.ThirteenCore5.rows42)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  have p2 := beatDeleteProfile order1 order2 3
    (by decide +kernel) (by decide +kernel) p1
  by_contra! atMost
  have stable := p2.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p2.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN13I42

namespace ExistingFirstBarrierN13I53

open ThirteenShallowEightSeven.Exclusions.N13I53

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.ThirteenCore6.rows53)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  have p2 := beatDeleteProfile order1 order2 3
    (by decide +kernel) (by decide +kernel) p1
  by_contra! atMost
  have stable := p2.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p2.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN13I53

namespace ExistingFirstBarrierN13I62

open ThirteenShallowEightSeven.Exclusions.N13I62

theorem target_requires_depth_more_than_one (ord : StrictOrder 13 ThirteenShallowEightSeven.ThirteenCore7.rows62)
    {b j : Nat} (actual : HasAtlasProfile (ofRows ord 12) 8 1 b j) : 1 < j := by
  have equalOrder : ord = sourceOrder := Subsingleton.elim _ _
  subst ord
  have raw := WeakDeletionProfiles.holds
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  let marked : CategoryOrder sourceOrder := (12 : Fin 13)
  let e : CategoryOrder order0 ≃o {z : CategoryOrder sourceOrder // z ≠ marked} :=
    deleteMarkOrderIso sourceOrder order0 12 (by decide +kernel)
  have p0 : OrderCategoryDepthAt (CategoryOrder order0) 2 2 b j :=
    OrderCategoryDepthAt.of_orderIso (P := CategoryOrder order0)
      (Q := {z : CategoryOrder sourceOrder // z ≠ marked}) raw.2.2 e
  have p1 := beatDeleteProfile order0 order1 3
    (by decide +kernel) (by decide +kernel) p0
  have p2 := beatDeleteProfile order1 order2 3
    (by decide +kernel) (by decide +kernel) p1
  by_contra! atMost
  have stable := p2.2.2.1
  have depth : leastStableSubdivisionDepth stable ≤ 1 := by
    rw [p2.2.2.2]
    exact atMost
  have first := ((leastStableSubdivisionDepth_le_iff stable 1).mp depth).1
  exact (no_first_cover_of_strict_edge_count order2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) first

#print axioms target_requires_depth_more_than_one

end ExistingFirstBarrierN13I62

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
