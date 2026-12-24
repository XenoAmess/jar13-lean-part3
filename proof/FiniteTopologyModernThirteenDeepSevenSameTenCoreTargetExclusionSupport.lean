module

public import FiniteTopologyModernThirteenDeepSevenSameThreeBeatProfileSupport
public import FiniteTopologyDeepEightDenseRetractSound

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology TwelveDeepSevenSame

set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem survivor_profile_of_actual {n : Nat} {full small : Rows}
    (source : StrictOrder (n+1) full) (target : StrictOrder n small) (mark : Fin (n+1))
    (agrees : ∀ i j : Fin n, strict small i j = strict full (mark.succAbove i) (mark.succAbove j))
    (actual : HasAtlasProfile (ofRows source mark) 7 2 7 1) :
    OrderCategoryDepthAt (CategoryOrder target) 2 2 7 1 := by
  letI : Fintype (ofRows source mark).Point := inferInstanceAs (Fintype (Fin (n+1)))
  letI : DecidableEq (ofRows source mark).Point := inferInstanceAs (DecidableEq (Fin (n+1)))
  have after := actual.2.choose_spec.2.holds.2.2
  exact after.of_orderIso (chosenLabelDeleteIso source target mark agrees)

theorem profile_descends_checked_beat {n : Nat} {r q : Rows} {b d : Nat}
    (ord : StrictOrder (n+1) r) (small : StrictOrder n q) (y w : Fin (n+1))
    (beat : (strict r y w = true ∧ ∀ z : Fin (n+1), strict r y z = true → leEncoded r w z = true) ∨
      (strict r w y = true ∧ ∀ z : Fin (n+1), strict r z y = true → leEncoded r z w = true))
    (cmp : ∀ a c : Fin n, strict q a c = strict r (y.succAbove a) (y.succAbove c))
    (profile : OrderCategoryDepthAt (CategoryOrder ord) 2 2 b d) :
    OrderCategoryDepthAt (CategoryOrder small) 2 2 b d := by
  have deletion : UpBeat (show CategoryOrder ord from y) ∨ DownBeat (show CategoryOrder ord from y) := by
    rcases beat with ⟨first,least⟩ | ⟨first,greatest⟩
    · exact Or.inl ⟨w,first,fun z yz => (leEncoded_iff ord _ _).mp (least z yz)⟩
    · exact Or.inr ⟨w,first,fun z zy => (leEncoded_iff ord _ _).mp (greatest z zy)⟩
  exact ((orderCategoryDepthAt_iff_of_beatDeletion deletion).mp profile).of_orderIso
    (chosenLabelDeleteIso ord small y cmp)

theorem firstCover_of_depthOne {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (profile : OrderCategoryDepthAt P 2 2 7 1) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) 2 := by
  classical
  obtain ⟨_,_,stable,depth⟩ := profile
  change Nat.find stable.1 = 1 at depth
  have atDepth := Nat.find_spec stable.1
  rw [depth] at atDepth
  exact atDepth.1

#print axioms survivor_profile_of_actual
#print axioms profile_descends_checked_beat
#print axioms firstCover_of_depthOne

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

