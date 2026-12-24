module

public import FiniteTopologyThirteenSingle327Gate26128To26256
public import FiniteTopologyThirteenSingle327Residual1829To1837Checked
public import FiniteTopologyThirteenSingle327Residual1837To1845Checked
public import FiniteTopologyThirteenSingle327Residual1845To1853Checked
public import FiniteTopologyThirteenSingle327Residual1853To1861Checked
public import FiniteTopologyThirteenSingle327Residual1861To1869Checked
public import FiniteTopologyThirteenSingle327Residual1869To1872Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_26128_26256 : ((third.drop 8128).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_26128_26256]
  have row1829 : indexedFinalGate [3112, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1829
  have row1830 : indexedFinalGate [3624, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1830
  have row1831 : indexedFinalGate [3624, 4056, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1831
  have row1832 : indexedFinalGate [3624, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1832
  have row1833 : indexedFinalGate [3880, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1833
  have row1834 : indexedFinalGate [3880, 4056, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1834
  have row1835 : indexedFinalGate [3880, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1835
  have row1836 : indexedFinalGate [3880, 4056, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1836
  have row1837 : indexedFinalGate [3880, 4056, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1837
  have row1838 : indexedFinalGate [3880, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1838
  have row1839 : indexedFinalGate [4008, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1839
  have row1840 : indexedFinalGate [4008, 4056, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1840
  have row1841 : indexedFinalGate [4008, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1841
  have row1842 : indexedFinalGate [4008, 4056, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1842
  have row1843 : indexedFinalGate [4008, 4056, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1843
  have row1844 : indexedFinalGate [4008, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1844
  have row1845 : indexedFinalGate [4008, 4056, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1845
  have row1846 : indexedFinalGate [4008, 4056, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1846
  have row1847 : indexedFinalGate [4008, 4056, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1847
  have row1848 : indexedFinalGate [4008, 4056, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1848
  have row1849 : indexedFinalGate [4072, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1849
  have row1850 : indexedFinalGate [4072, 4056, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1850
  have row1851 : indexedFinalGate [4072, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1851
  have row1852 : indexedFinalGate [4072, 4056, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1852
  have row1853 : indexedFinalGate [4072, 4056, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1853
  have row1854 : indexedFinalGate [4072, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1854
  have row1855 : indexedFinalGate [4072, 4056, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1855
  have row1856 : indexedFinalGate [4072, 4056, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1856
  have row1857 : indexedFinalGate [4072, 4056, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1857
  have row1858 : indexedFinalGate [4072, 4056, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1858
  have row1859 : indexedFinalGate [4072, 4056, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1859
  have row1860 : indexedFinalGate [4072, 4056, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1860
  have row1861 : indexedFinalGate [4072, 4056, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1861
  have row1862 : indexedFinalGate [4072, 4056, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1862
  have row1863 : indexedFinalGate [4072, 4056, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1863
  have row1864 : indexedFinalGate [3592, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1864
  have row1865 : indexedFinalGate [3592, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1865
  have row1866 : indexedFinalGate [3848, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1866
  have row1867 : indexedFinalGate [3848, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1867
  have row1868 : indexedFinalGate [3848, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1868
  have row1869 : indexedFinalGate [3848, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1869
  have row1870 : indexedFinalGate [3848, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1870
  have row1871 : indexedFinalGate [3976, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1871
  simp only [residualRowsWindow26128, List.all_cons, List.all_nil, Bool.true_and, row1829, row1830, row1831, row1832, row1833, row1834, row1835, row1836, row1837, row1838, row1839, row1840, row1841, row1842, row1843, row1844, row1845, row1846, row1847, row1848, row1849, row1850, row1851, row1852, row1853, row1854, row1855, row1856, row1857, row1858, row1859, row1860, row1861, row1862, row1863, row1864, row1865, row1866, row1867, row1868, row1869, row1870, row1871]

#print axioms checked_window_26128_26256

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
