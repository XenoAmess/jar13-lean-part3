module

public import FiniteTopologyR865ExceptionalTenThroughTwelveMarkedRoutes
public import FiniteTopologyR865ExceptionalTenOriginalMarkedSample10At0000
public import FiniteTopologyR865ExceptionalTenOriginalMarkedSample11At0000
public import FiniteTopologyR865ExceptionalTenOriginalMarkedSample11At0008
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow11At0001To0008
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow11At0009To0017
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow11At0017To0025
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow11At0025To0034
public import FiniteTopologyR865CensusExtractMembership

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts

open ThirteenExceptionalTenCoreMarkCheck ThirteenExceptionalTenCorePadding

theorem seedsMarkedCheckedThroughTwelve :
    seeds.all (markedCutCheck 10 (Route.keys throughTwelveRoutes)) = true := by
  apply Array.all_eq_true'.mpr
  intro row listed
  obtain ⟨index,bound,aligned⟩ := Array.mem_iff_getElem.mp listed
  have atZero : index = 0 := by
    change index < 1 at bound
    omega
  subst index
  rw [markedCutCheck_throughTwelveRoutes (by decide)]
  exact aligned ▸ originalMarkedSample10At0000

theorem rows1MarkedCheckedThroughTwelve :
    rows1.all (markedCutCheck 11 (Route.keys throughTwelveRoutes)) = true := by
  apply Array.all_eq_true'.mpr
  intro row listed
  obtain ⟨index,bound,aligned⟩ := Array.mem_iff_getElem.mp listed
  have endOfBank : index < 34 := by simpa only [count1] using bound
  rw [markedCutCheck_throughTwelveRoutes (by decide)]
  by_cases atZero : index = 0
  · subst index
    exact aligned ▸ originalMarkedSample11At0000
  by_cases beforeEight : index < 8
  · exact Array.all_eq_true'.mp originalMarkedWindow11At0001To0008 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 1) (stop := 8) (by omega) (by omega))
  by_cases atEight : index = 8
  · subst index
    exact aligned ▸ originalMarkedSample11At0008
  by_cases beforeSeventeen : index < 17
  · exact Array.all_eq_true'.mp originalMarkedWindow11At0009To0017 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 9) (stop := 17) (by omega) (by omega))
  by_cases beforeTwentyFive : index < 25
  · exact Array.all_eq_true'.mp originalMarkedWindow11At0017To0025 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 17) (stop := 25) (by omega) (by omega))
  exact Array.all_eq_true'.mp originalMarkedWindow11At0025To0034 row
    (MaximalCensusReferee.member_in_census_extract index bound aligned
      (start := 25) (stop := 34) (by omega) (by omega))

#print axioms seedsMarkedCheckedThroughTwelve
#print axioms rows1MarkedCheckedThroughTwelve
end FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts