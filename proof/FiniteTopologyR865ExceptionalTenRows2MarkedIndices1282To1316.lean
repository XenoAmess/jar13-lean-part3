module

public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1282To1286
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1286To1290
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1290To1294
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1294To1298
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1298To1302
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1302To1306
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1306To1310
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1310To1314
public import FiniteTopologyR865ExceptionalTenOriginalMarkedWindow12At1314To1316
public import FiniteTopologyR865CensusExtractMembership

public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts

open ThirteenExceptionalTenCoreMarkCheck ThirteenExceptionalTenCorePadding

theorem originalRows2MarkedIndices1282To1316 (row : Rows) (idx : Nat)
    (valid : idx < rows2.size) (same : rows2[idx]'valid = row)
    (low : 1282 ≤ idx) (high : idx < 1316) :
    markedCutCheck 12 (Route.keys routes) row = true := by
  by_cases within0 : idx < 1286
  · exact Array.all_eq_true'.mp originalMarkedWindow12At1282To1286 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1282) (stop := 1286) (by omega) (by omega))
  have lower0 : 1286 ≤ idx := by omega
  by_cases within1 : idx < 1290
  · exact Array.all_eq_true'.mp originalMarkedWindow12At1286To1290 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1286) (stop := 1290) (by omega) (by omega))
  have lower1 : 1290 ≤ idx := by omega
  by_cases within2 : idx < 1294
  · exact Array.all_eq_true'.mp originalMarkedWindow12At1290To1294 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1290) (stop := 1294) (by omega) (by omega))
  have lower2 : 1294 ≤ idx := by omega
  by_cases within3 : idx < 1298
  · exact Array.all_eq_true'.mp originalMarkedWindow12At1294To1298 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1294) (stop := 1298) (by omega) (by omega))
  have lower3 : 1298 ≤ idx := by omega
  by_cases within4 : idx < 1302
  · exact Array.all_eq_true'.mp originalMarkedWindow12At1298To1302 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1298) (stop := 1302) (by omega) (by omega))
  have lower4 : 1302 ≤ idx := by omega
  by_cases within5 : idx < 1306
  · exact Array.all_eq_true'.mp originalMarkedWindow12At1302To1306 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1302) (stop := 1306) (by omega) (by omega))
  have lower5 : 1306 ≤ idx := by omega
  by_cases within6 : idx < 1310
  · exact Array.all_eq_true'.mp originalMarkedWindow12At1306To1310 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1306) (stop := 1310) (by omega) (by omega))
  have lower6 : 1310 ≤ idx := by omega
  by_cases within7 : idx < 1314
  · exact Array.all_eq_true'.mp originalMarkedWindow12At1310To1314 row
      (MaximalCensusReferee.member_in_census_extract idx valid same
        (start := 1310) (stop := 1314) (by omega) (by omega))
  have lower7 : 1314 ≤ idx := by omega
  exact Array.all_eq_true'.mp originalMarkedWindow12At1314To1316 row
    (MaximalCensusReferee.member_in_census_extract idx valid same
      (start := 1314) (stop := 1316) (by omega) (by omega))

#print axioms originalRows2MarkedIndices1282To1316

end FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts
