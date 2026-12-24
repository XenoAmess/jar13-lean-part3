module

public import FiniteTopologyLSMarkedThirteenDualOneOutsiderModernCaseData

@[expose] public section

/-! Rule out both singleton-outsider orientations for the actual atlas profile. -/

namespace FiniteTopology.MarkedOrder.ThirteenDualOneOutsider

open Topology ThirteenDualPath

theorem five_five_of_actual_two_contractible_links
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irreducible : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (lower : ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}))
    (upper : ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y})) :
    Nat.card {y : M.Point // y < M.mark} = 5 ∧
      Nat.card {y : M.Point // M.mark < y} = 5 ∧
      Nat.card {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y} = 2 := by
  obtain ⟨changed,_,nonBeat,before,after⟩ := actual_endpoints M actual
  rcases actual_link_sizes M size actual irreducible lower upper with fiveFive | fiveSix | sixFive
  · exact Prod.mk_inj.mp fiveFive |>.imp_right Prod.mk_inj.mp
  · obtain ⟨lowerSize,upperSize,asideSize⟩ := Prod.mk_inj.mp fiveSix |>.imp_right Prod.mk_inj.mp
    obtain ⟨lowerIso⟩ := ThirteenContractibleLinks.lower_link_model
      (Or.inl rfl) lowerSize (not_or.mp nonBeat).2 irreducible lower
    obtain ⟨upperIso⟩ := ThirteenContractibleLinks.upper_link_model
      (Or.inr rfl) upperSize nonBeat irreducible upper
    obtain ⟨other⟩ := oneOutsider asideSize
    obtain ⟨down,downMem,up,upMem,order,iso,pin⟩ := covers_actual lowerIso upperIso other size
    exact False.elim (changed (frameVerified_sound witnesses56_checked
      (attachment_mem downMem upMem) order iso pin irreducible before after))
  · obtain ⟨lowerSize,upperSize,asideSize⟩ := Prod.mk_inj.mp sixFive |>.imp_right Prod.mk_inj.mp
    obtain ⟨lowerIso⟩ := ThirteenContractibleLinks.lower_link_model
      (Or.inr rfl) lowerSize (not_or.mp nonBeat).2 irreducible lower
    obtain ⟨upperIso⟩ := ThirteenContractibleLinks.upper_link_model
      (Or.inl rfl) upperSize nonBeat irreducible upper
    obtain ⟨other⟩ := oneOutsider asideSize
    obtain ⟨down,downMem,up,upMem,order,iso,pin⟩ := covers_actual lowerIso upperIso other size
    exact False.elim (changed (frameVerified_sound witnesses65_checked
      (attachment_mem downMem upMem) order iso pin irreducible before after))

#print axioms five_five_of_actual_two_contractible_links

end FiniteTopology.MarkedOrder.ThirteenDualOneOutsider
