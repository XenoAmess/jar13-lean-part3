module

public import ThirteenOneBeatScreenShards
public import ThirteenOneBeatCoreLinks00
public import ThirteenOneBeatCoreLinks01
public import ThirteenOneBeatCoreLinks02
public import ThirteenOneBeatCoreLinks03
public import ThirteenOneBeatCoreLinks04
public import ThirteenOneBeatCoreLinks05

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Quotient

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def canonicalCores : List Rows := [
  [4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4064, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4064, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 3592, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 3848, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4040, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4040, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4040, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 0],
  [4092, 4092, 3072, 3072, 0, 0, 0, 0, 0, 0, 0, 0],
  [4092, 4092, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4092, 4092, 3840, 3840, 0, 0, 0, 0, 0, 0, 0, 0],
  [4092, 4092, 3968, 3968, 0, 0, 0, 0, 0, 0, 0, 0],
  [4092, 4092, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 0],
  [4092, 4092, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0],
  [4092, 4092, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 0]
 ]

def allBanks : List (List CoreLink) := [L00.bank, L01.bank, L02.bank, L03.bank, L04.bank, L05.bank]

def coreLinks : List CoreLink := allBanks.flatten

theorem model_count : canonicalCores.length = 49 := rfl

theorem checked : ∀ link ∈ coreLinks, link.checked = true := by
  intro link h
  obtain ⟨part,inBank,inPart⟩ := List.mem_flatten.mp h
  simp only [allBanks,List.mem_cons,List.not_mem_nil,or_false] at inBank
  rcases inBank with rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp L00.checked link inPart
  · exact List.all_eq_true.mp L01.checked link inPart
  · exact List.all_eq_true.mp L02.checked link inPart
  · exact List.all_eq_true.mp L03.checked link inPart
  · exact List.all_eq_true.mp L04.checked link inPart
  · exact List.all_eq_true.mp L05.checked link inPart

theorem retained_covered : coreLinks.map CoreLink.raw = Screen.retainedRows := by decide +kernel
theorem links_model_membership : coreLinks.all (fun row => canonicalCores.contains row.model) = true := by decide +kernel

theorem core_model_of_retained {r : Rows} (listed : r ∈ Screen.retainedRows) (ord : StrictOrder 12 r) :
    ∃ q ∈ canonicalCores, ∃ target : StrictOrder 12 q, Nonempty (CategoryOrder ord ≃o CategoryOrder target) := by
  rw [← retained_covered] at listed
  obtain ⟨link,inBank,rfl⟩ := List.mem_map.mp listed
  have output := List.contains_iff_mem.mp (List.all_eq_true.mp links_model_membership link inBank)
  obtain ⟨target, verified⟩ := core_link_sound link (checked link inBank) ord
  exact ⟨link.model,output,target,verified⟩

#print axioms model_count
#print axioms core_model_of_retained

end ThirteenNoBeatLayout.OneBeatCore.Quotient
