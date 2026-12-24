module

public import ThirteenTenCoreIntermediate13Cover00
public import ThirteenTenCoreIntermediate13Cover01
public import ThirteenTenCoreIntermediate13Cover02
public import ThirteenTenCoreIntermediate13Cover03
public import ThirteenTenCoreIntermediate13Cover04
public import ThirteenTenCoreIntermediate13Cover05
public import ThirteenTenCoreIntermediate13Cover06
public import ThirteenTenCoreIntermediate13Cover07
public import ThirteenTenCoreIntermediate13Cover08
public import ThirteenTenCoreIntermediateModels
public import ThirteenNoBeatWeakShardSound
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.Intermediate.S13

open FiniteTopology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem count : (beatInsertionDescriptors 11 origin).length = 817 := by decide +kernel
theorem bank_known : linkBank.toList.all (fun item => models.contains item.link.model) = true := by decide +kernel

theorem in_block (i : Fin 9) :
    coversInBlock (96*i.val) (min 96 (817-96*i.val)) = true := by
  fin_cases i
  · exact covered00
  · exact covered01
  · exact covered02
  · exact covered03
  · exact covered04
  · exact covered05
  · exact covered06
  · exact covered07
  · exact covered08

theorem complete : coveredByLookup := by
  intro d listed
  obtain ⟨i,member⟩ := ThirteenNoBeatLayout.mem_take_drop96 listed
  have slots : ((beatInsertionDescriptors 11 origin).length + 95) / 96 = 9 := by simp [count]
  let k := Fin.cast slots i
  have here : d ∈ ((beatInsertionDescriptors 11 origin).drop (96*k.val)).take (min 96 (817-96*k.val)) := by
    simpa only [k,Fin.val_cast,count] using member
  exact List.all_eq_true.mp (in_block k) (appendDownUp 11 origin d) (List.mem_map.mpr ⟨d,here,rfl⟩)

theorem checked_model {raw : Rows} (scanned : hasCoreLink linkBank raw = true)
    (ord : StrictOrder 12 raw) :
    ∃ row ∈ models, ∃ repOrder : StrictOrder 12 row,
      Nonempty (CategoryOrder ord ≃o CategoryOrder repOrder) := by
  obtain ⟨found,member,same⟩ := coreLinkLookup_sound scanned
  subst raw
  have valid : found.link.checked = true := sound member
  have toList : found ∈ linkBank.toList := by simpa using member
  have saved := List.contains_iff_mem.mp (List.all_eq_true.mp bank_known found toList)
  obtain ⟨rep,⟨iso⟩⟩ := core_link_sound found.link valid ord
  exact ⟨found.link.model,saved,rep,⟨iso⟩⟩

theorem in_known_models {d : DownUpDescriptor} (listed : d ∈ beatInsertionDescriptors 11 origin)
    (ord : StrictOrder 12 (appendDownUp 11 origin d)) :
    ∃ row ∈ models, ∃ repOrder : StrictOrder 12 row,
      Nonempty (CategoryOrder ord ≃o CategoryOrder repOrder) :=
  checked_model (complete d listed) ord

#print axioms complete
#print axioms in_known_models

end ThirteenTenCore.Intermediate.S13
