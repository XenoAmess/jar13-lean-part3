module

public import FiniteTopologyTwelveDeepSixFourSeedSift

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def base406 : List Nat := [0,0,0,0]
def choices406 := nextMasks base406
def suffix406 (a : Nat) := choices406.filter fun x => decide (a ≤ x)
def pairs406 := choices406.flatMap fun a => (suffix406 a).map fun b => (a,b)
def check406 (p : Nat × Nat) :=
  let tails := (suffix406 p.1).filter fun x => decide (p.2 ≤ x)
  (listsNondecreasing tails 4).all fun tail => topTest 4 6 base406 (p.1 :: p.2 :: tail)

theorem of_pair_checks (tested : pairs406.all check406 = true) : LayoutCovered 4 0 6 := by
  apply of_base_tests rfl
  intro base member
  have root : base = base406 := List.mem_singleton.mp member
  subst base
  apply List.all_eq_true.mpr
  intro tops ht
  change tops ∈ listsNondecreasing choices406 (5+1) at ht
  rw [listsNondecreasing] at ht
  obtain ⟨a, ha, hit⟩ := List.mem_flatMap.mp ht
  obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp hit
  change rest ∈ listsNondecreasing (suffix406 a) (4+1) at hr
  rw [listsNondecreasing] at hr
  obtain ⟨b, hb, hit2⟩ := List.mem_flatMap.mp hr
  obtain ⟨tail, ht2, rfl⟩ := List.mem_map.mp hit2
  have pair : (a,b) ∈ pairs406 :=
    List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  have ok := List.all_eq_true.mp tested (a,b) pair
  exact List.all_eq_true.mp ok _ ht2

#print axioms of_pair_checks

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
