module

public import FiniteTopologyModernSevenDeepPositiveCatalogue
public import FiniteTopologyModernSevenSameCandidateRejection
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenEndpoints

/-- Historical strict adjacency row of the unique published representative. -/
def archivalRow : Rows := [1072,2032,1984,1984,0,0,0,0,0,0,0,2041]

theorem row_zero_is_archival : TwelveDeepSevenRows.row 0 = archivalRow := by
  decide +kernel

def Represents (M : MarkedOrder.{0}) : Prop :=
  ∃ iso : CategoryOrder (TwelveDeepSevenRows.order 0) ≃o M.Point,
    iso (Fin.last 11) = M.mark

theorem actual_of_singleton (M : MarkedOrder.{0}) [Finite M.Point]
    (representative : Represents M) : HasAtlasProfile M 7 2 5 2 := by
  obtain ⟨iso,pin⟩ := representative
  exact Target00.actual.of_orderIso iso pin

/-- Six pairwise separated top vertices force more than five categorical opens. -/
theorem no_five_cover_of_six_clique {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (tips : Fin 6 → Fin n) (injective : Function.Injective tips)
    (height : ∀ a b c : Fin n, strict r a b = true → strict r b c = true → False)
    (pairs : ∀ i j : Fin 6, i ≠ j → ∃ a b : Fin n, a ≠ b ∧
      strict r a (tips i) = true ∧ strict r a (tips j) = true ∧
      strict r b (tips i) = true ∧ strict r b (tips j) = true) :
    ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 5 := by
  classical
  intro cover
  obtain ⟨charts,categorical,covering⟩ := cover
  let tip (i : Fin 6) : WithLowerSet (CategoryOrder ord) := WithLowerSet.toLowerSet (tips i)
  let chosen (i : Fin 6) := Classical.choose (covering (tip i))
  have has (i : Fin 6) : tip i ∈ charts (chosen i) := Classical.choose_spec (covering (tip i))
  have apart : Function.Injective chosen := by
    intro i j equal
    by_contra diff
    obtain ⟨a,b,distinct,ai,aj,bi,bj⟩ := pairs i j diff
    have flat : HeightLEOne (CategoryOrder ord) := fun {p q r} pq qr => height p q r pq qr
    exact separate_common_predecessors flat (categorical (chosen i))
      (fun same => diff (injective same)) distinct ai aj bi bj (has i) (equal.symm ▸ has j)
  have enough := Fintype.card_le_of_injective chosen apart
  exact (by decide : ¬ (6 ≤ 5)) (by simpa only [Fintype.card_fin] using enough)

theorem target_depth_one_denies_two (M : MarkedOrder.{0}) [Finite M.Point]
    (first : HasAtlasProfile M 7 2 5 1) (second : HasAtlasProfile M 7 2 5 2) : False := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  have h1 := first
  have h2 := second
  obtain ⟨_,_,_,e1⟩ := h1
  obtain ⟨_,_,_,e2⟩ := h2
  have profile := e1.holds.2.2
  have coverAt := Nat.find_spec profile.2.2.1.1
  have tag : Nat.find profile.2.2.1.1 = 1 := profile.2.2.2
  rw [tag] at coverAt
  exact (firstCoverDenied_of_stable_depth_two e2.holds.2.2) coverAt.1

#print axioms row_zero_is_archival
#print axioms actual_of_singleton
#print axioms no_five_cover_of_six_clique
#print axioms target_depth_one_denies_two

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
