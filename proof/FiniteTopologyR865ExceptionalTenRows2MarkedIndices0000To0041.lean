module

public import FiniteTopologyR865ExceptionalTenOriginalMarkedSample12At0000
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0001To0009
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0009To0013
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0013To0017
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0017To0021
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0021To0025
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0025To0029
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0029To0033
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0033To0037
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At0037To0041
public import FiniteTopologyR865CensusExtractMembership

public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts

open ThirteenExceptionalTenCoreMarkCheck ThirteenExceptionalTenCorePadding

theorem originalRows2MarkedIndices0000To0041 (row : Rows) (idx : Nat)
    (valid : idx < rows2.size) (same : rows2[idx]'valid = row)
    (low : 0 ≤ idx) (high : idx < 41) :
    markedCutCheck 12 (Route.keys routes) row = true := by
  by_cases within0 : idx < 1
  · have equal : idx = 0 := by omega
    subst idx
    exact same ▸ originalMarkedSample12At0000
  have lower0 : 1 ≤ idx := by omega
  by_cases within1 : idx < 9
  · exact Array.all_eq_true'.mp originalMarkedWindow12At0001To0009 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1) (stop := 9) (by omega) (by omega))
  have lower1 : 9 ≤ idx := by omega
  by_cases within2 : idx < 13
  · exact Array.all_eq_true'.mp originalMarkedWindow12At0009To0013 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 9) (stop := 13) (by omega) (by omega))
  have lower2 : 13 ≤ idx := by omega
  by_cases within3 : idx < 17
  · exact Array.all_eq_true'.mp originalMarkedWindow12At0013To0017 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 13) (stop := 17) (by omega) (by omega))
  have lower3 : 17 ≤ idx := by omega
  by_cases within4 : idx < 21
  · exact Array.all_eq_true'.mp originalMarkedWindow12At0017To0021 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 17) (stop := 21) (by omega) (by omega))
  have lower4 : 21 ≤ idx := by omega
  by_cases within5 : idx < 25
  · exact Array.all_eq_true'.mp originalMarkedWindow12At0021To0025 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 21) (stop := 25) (by omega) (by omega))
  have lower5 : 25 ≤ idx := by omega
  by_cases within6 : idx < 29
  · exact Array.all_eq_true'.mp originalMarkedWindow12At0025To0029 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 25) (stop := 29) (by omega) (by omega))
  have lower6 : 29 ≤ idx := by omega
  by_cases within7 : idx < 33
  · exact Array.all_eq_true'.mp originalMarkedWindow12At0029To0033 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 29) (stop := 33) (by omega) (by omega))
  have lower7 : 33 ≤ idx := by omega
  by_cases within8 : idx < 37
  · exact Array.all_eq_true'.mp originalMarkedWindow12At0033To0037 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 33) (stop := 37) (by omega) (by omega))
  have lower8 : 37 ≤ idx := by omega
  exact Array.all_eq_true'.mp originalMarkedWindow12At0037To0041 row
    (MaximalCensusReferee.member_in_census_extract idx valid same
      (start := 37) (stop := 41) (by omega) (by omega))

#print axioms originalRows2MarkedIndices0000To0041

end FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts
