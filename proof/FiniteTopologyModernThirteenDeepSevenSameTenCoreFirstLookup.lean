module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes00
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes01
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes02
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes03
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes04
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes05
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes06
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes07
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes08
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes09
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes10
public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstRoutes11
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000


def tables : Array (Unit → Array {route : OrdinaryRoute 11 // route.check models.toArray = true}) :=
  #[Chunk000.checked, Chunk001.checked, Chunk002.checked, Chunk003.checked, Chunk004.checked, Chunk005.checked, Chunk006.checked, Chunk007.checked, Chunk008.checked, Chunk009.checked, Chunk010.checked, Chunk011.checked, Chunk012.checked, Chunk013.checked, Chunk014.checked, Chunk015.checked, Chunk016.checked, Chunk017.checked, Chunk018.checked, Chunk019.checked, Chunk020.checked, Chunk021.checked, Chunk022.checked, Chunk023.checked, Chunk024.checked, Chunk025.checked, Chunk026.checked, Chunk027.checked, Chunk028.checked, Chunk029.checked, Chunk030.checked, Chunk031.checked, Chunk032.checked, Chunk033.checked, Chunk034.checked, Chunk035.checked, Chunk036.checked, Chunk037.checked, Chunk038.checked, Chunk039.checked, Chunk040.checked, Chunk041.checked, Chunk042.checked, Chunk043.checked, Chunk044.checked, Chunk045.checked, Chunk046.checked, Chunk047.checked, Chunk048.checked, Chunk049.checked, Chunk050.checked, Chunk051.checked, Chunk052.checked, Chunk053.checked, Chunk054.checked, Chunk055.checked, Chunk056.checked, Chunk057.checked, Chunk058.checked, Chunk059.checked, Chunk060.checked, Chunk061.checked, Chunk062.checked, Chunk063.checked, Chunk064.checked, Chunk065.checked, Chunk066.checked, Chunk067.checked, Chunk068.checked, Chunk069.checked]

def lookup (index : Nat) : Option {route : OrdinaryRoute 11 // route.check models.toArray = true} := do
  let block ← tables[index / 16]?
  (block ())[index % 16]?

def inputRows (indices : List Nat) : List Rows :=
  indices.filterMap fun i => (lookup i).map (fun row => row.val.row)


end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute
