module

public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0000To0041
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0041To0129
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0129To0130
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0130To0258
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0258To0386
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0386To0514
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0514To0642
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0642To0770
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0770To0898
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices0898To1026
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices1026To1154
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices1154To1282
public import FiniteTopologyR865ExceptionalTenRows2MarkedIndices1282To1316

public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts

open ThirteenExceptionalTenCoreMarkCheck ThirteenExceptionalTenCorePadding

theorem fullOriginalRows2Checked :
    rows2.all (markedCutCheck 12 (Route.keys routes)) = true := by
  apply Array.all_eq_true'.mpr
  intro row listed
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp listed
  have inBank : index < 1316 := by simpa only [count2] using bound
  by_cases within41 : index < 41
  · exact originalRows2MarkedIndices0000To0041 row index bound aligned (by omega) (by omega)
  by_cases within129 : index < 129
  · exact originalRows2MarkedIndices0041To0129 row index bound aligned (by omega) (by omega)
  by_cases within130 : index < 130
  · exact originalRows2MarkedIndices0129To0130 row index bound aligned (by omega) (by omega)
  by_cases within258 : index < 258
  · exact originalRows2MarkedIndices0130To0258 row index bound aligned (by omega) (by omega)
  by_cases within386 : index < 386
  · exact originalRows2MarkedIndices0258To0386 row index bound aligned (by omega) (by omega)
  by_cases within514 : index < 514
  · exact originalRows2MarkedIndices0386To0514 row index bound aligned (by omega) (by omega)
  by_cases within642 : index < 642
  · exact originalRows2MarkedIndices0514To0642 row index bound aligned (by omega) (by omega)
  by_cases within770 : index < 770
  · exact originalRows2MarkedIndices0642To0770 row index bound aligned (by omega) (by omega)
  by_cases within898 : index < 898
  · exact originalRows2MarkedIndices0770To0898 row index bound aligned (by omega) (by omega)
  by_cases within1026 : index < 1026
  · exact originalRows2MarkedIndices0898To1026 row index bound aligned (by omega) (by omega)
  by_cases within1154 : index < 1154
  · exact originalRows2MarkedIndices1026To1154 row index bound aligned (by omega) (by omega)
  by_cases within1282 : index < 1282
  · exact originalRows2MarkedIndices1154To1282 row index bound aligned (by omega) (by omega)
  exact originalRows2MarkedIndices1282To1316 row index bound aligned (by omega) (by omega)

#print axioms fullOriginalRows2Checked

end FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts
