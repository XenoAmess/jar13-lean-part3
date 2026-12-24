module

public import FiniteTopologyThirteenSingle327Gate26256To26384
public import FiniteTopologyThirteenSingle327Residual1872To1880Checked
public import FiniteTopologyThirteenSingle327Residual1880To1888Checked
public import FiniteTopologyThirteenSingle327Residual1888To1896Checked
public import FiniteTopologyThirteenSingle327Residual1896To1904Checked
public import FiniteTopologyThirteenSingle327Residual1904To1912Checked
public import FiniteTopologyThirteenSingle327Residual1912To1914Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_26256_26384 : ((third.drop 8256).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_26256_26384]
  have row1872 : indexedFinalGate [3976, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1872
  have row1873 : indexedFinalGate [3976, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1873
  have row1874 : indexedFinalGate [3976, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1874
  have row1875 : indexedFinalGate [3976, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1875
  have row1876 : indexedFinalGate [3976, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1876
  have row1877 : indexedFinalGate [3976, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1877
  have row1878 : indexedFinalGate [3976, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1878
  have row1879 : indexedFinalGate [3976, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1879
  have row1880 : indexedFinalGate [4040, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1880
  have row1881 : indexedFinalGate [4040, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1881
  have row1882 : indexedFinalGate [4040, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1882
  have row1883 : indexedFinalGate [4040, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1883
  have row1884 : indexedFinalGate [4040, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1884
  have row1885 : indexedFinalGate [4040, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1885
  have row1886 : indexedFinalGate [4040, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1886
  have row1887 : indexedFinalGate [4040, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1887
  have row1888 : indexedFinalGate [4040, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1888
  have row1889 : indexedFinalGate [4040, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1889
  have row1890 : indexedFinalGate [4040, 4088, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1890
  have row1891 : indexedFinalGate [4040, 4088, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1891
  have row1892 : indexedFinalGate [4040, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1892
  have row1893 : indexedFinalGate [4040, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1893
  have row1894 : indexedFinalGate [4072, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1894
  have row1895 : indexedFinalGate [4072, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1895
  have row1896 : indexedFinalGate [4072, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1896
  have row1897 : indexedFinalGate [4072, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1897
  have row1898 : indexedFinalGate [4072, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1898
  have row1899 : indexedFinalGate [4072, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1899
  have row1900 : indexedFinalGate [4072, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1900
  have row1901 : indexedFinalGate [4072, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1901
  have row1902 : indexedFinalGate [4072, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1902
  have row1903 : indexedFinalGate [4072, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1903
  have row1904 : indexedFinalGate [4072, 4088, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1904
  have row1905 : indexedFinalGate [4072, 4088, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1905
  have row1906 : indexedFinalGate [4072, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1906
  have row1907 : indexedFinalGate [4072, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1907
  have row1908 : indexedFinalGate [4072, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1908
  have row1909 : indexedFinalGate [4072, 4088, 4088, 3072, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1909
  have row1910 : indexedFinalGate [4072, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1910
  have row1911 : indexedFinalGate [4072, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1911
  have row1912 : indexedFinalGate [4072, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1912
  have row1913 : indexedFinalGate [4072, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1913
  simp only [residualRowsWindow26256, List.all_cons, List.all_nil, Bool.true_and, row1872, row1873, row1874, row1875, row1876, row1877, row1878, row1879, row1880, row1881, row1882, row1883, row1884, row1885, row1886, row1887, row1888, row1889, row1890, row1891, row1892, row1893, row1894, row1895, row1896, row1897, row1898, row1899, row1900, row1901, row1902, row1903, row1904, row1905, row1906, row1907, row1908, row1909, row1910, row1911, row1912, row1913]

#print axioms checked_window_26256_26384

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
