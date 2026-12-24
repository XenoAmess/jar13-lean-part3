module

public import FiniteTopologyR865FourRoofMarkedAssembly
public import ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch003
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch004
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch010
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch002
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch011
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch012
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch008
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch013
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch006
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch005
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch007
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch009
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch014
public import ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch001

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace MarkedAssembly
open RoutedIndex RigidElevenPaddingDenials ThirteenExceptionalTenCoreMarkCheck

def bank08 : PaddingBank :=
  ⟨ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08.seeds, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08.rows1, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08.markedRows,
   ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08.stages, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08.seedsChecked, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08.rows1Checked⟩

theorem placed08 : (FixedRows.Marked.table.rows.drop 8 |>.take 4).map Prod.snd =
    bank08.seeds.toList := by rfl

#print axioms placed08

def ds08 : List DenialModel := ((((((MarkedKeysBatch003.Path15Model02.models ++ (MarkedKeysBatch004.Path15Model03.models ++ MarkedKeysBatch010.Path15Model04.models)) ++ (MarkedKeysBatch002.Path15Model05.models ++ (MarkedKeysBatch002.Path15Model06.models ++ MarkedKeysBatch004.Path15Model07.models))) ++ ((MarkedKeysBatch002.Path15Model08.models ++ (MarkedKeysBatch002.Path15Model09.models ++ MarkedKeysBatch011.Path15Model10.models)) ++ (MarkedKeysBatch012.Path15Model11.models ++ (MarkedKeysBatch008.Path16Model00.models ++ MarkedKeysBatch011.Path16Model01.models)))) ++ (((MarkedKeysBatch011.Path16Model02.models ++ (MarkedKeysBatch011.Path16Model03.models ++ MarkedKeysBatch010.Path16Model04.models)) ++ (MarkedKeysBatch012.Path16Model05.models ++ (MarkedKeysBatch013.Path16Model06.models ++ MarkedKeysBatch013.Path16Model07.models))) ++ ((MarkedKeysBatch013.Path16Model08.models ++ (MarkedKeysBatch003.Path16Model09.models ++ MarkedKeysBatch003.Path16Model10.models)) ++ (MarkedKeysBatch006.Path16Model11.models ++ (MarkedKeysBatch005.Path17Model00.models ++ MarkedKeysBatch007.Path17Model01.models))))) ++ ((((MarkedKeysBatch011.Path17Model02.models ++ (MarkedKeysBatch006.Path17Model03.models ++ MarkedKeysBatch007.Path17Model04.models)) ++ (MarkedKeysBatch009.Path17Model05.models ++ (MarkedKeysBatch009.Path17Model06.models ++ MarkedKeysBatch007.Path17Model07.models))) ++ ((MarkedKeysBatch005.Path17Model08.models ++ (MarkedKeysBatch010.Path17Model09.models ++ MarkedKeysBatch014.Path17Model10.models)) ++ (MarkedKeysBatch008.Path17Model11.models ++ (MarkedKeysBatch005.Path18Model00.models ++ MarkedKeysBatch013.Path18Model01.models)))) ++ (((MarkedKeysBatch013.Path18Model02.models ++ (MarkedKeysBatch013.Path18Model03.models ++ MarkedKeysBatch013.Path18Model04.models)) ++ (MarkedKeysBatch013.Path18Model05.models ++ (MarkedKeysBatch013.Path18Model06.models ++ MarkedKeysBatch013.Path18Model07.models))) ++ ((MarkedKeysBatch013.Path18Model08.models ++ (MarkedKeysBatch013.Path18Model09.models ++ MarkedKeysBatch013.Path18Model10.models)) ++ (MarkedKeysBatch005.Path18Model11.models ++ (MarkedKeysBatch007.Path19Model00.models ++ MarkedKeysBatch007.Path19Model01.models)))))) ++ (((((MarkedKeysBatch007.Path19Model02.models ++ (MarkedKeysBatch009.Path19Model03.models ++ MarkedKeysBatch007.Path19Model04.models)) ++ (MarkedKeysBatch007.Path19Model05.models ++ (MarkedKeysBatch009.Path19Model06.models ++ MarkedKeysBatch007.Path19Model07.models))) ++ ((MarkedKeysBatch009.Path19Model08.models ++ (MarkedKeysBatch009.Path19Model09.models ++ MarkedKeysBatch013.Path19Model10.models)) ++ (MarkedKeysBatch007.Path19Model11.models ++ (MarkedKeysBatch013.Path20Model00.models ++ MarkedKeysBatch010.Path20Model01.models)))) ++ (((MarkedKeysBatch009.Path20Model02.models ++ (MarkedKeysBatch010.Path20Model03.models ++ MarkedKeysBatch010.Path20Model04.models)) ++ (MarkedKeysBatch010.Path20Model05.models ++ (MarkedKeysBatch012.Path20Model06.models ++ MarkedKeysBatch010.Path20Model07.models))) ++ ((MarkedKeysBatch014.Path20Model08.models ++ (MarkedKeysBatch014.Path20Model09.models ++ MarkedKeysBatch008.Path20Model10.models)) ++ (MarkedKeysBatch007.Path20Model11.models ++ (MarkedKeysBatch007.Path21Model00.models ++ MarkedKeysBatch012.Path21Model01.models))))) ++ ((((MarkedKeysBatch010.Path21Model02.models ++ (MarkedKeysBatch013.Path21Model03.models ++ MarkedKeysBatch013.Path21Model04.models)) ++ (MarkedKeysBatch013.Path21Model05.models ++ (MarkedKeysBatch011.Path21Model06.models ++ MarkedKeysBatch013.Path21Model07.models))) ++ ((MarkedKeysBatch013.Path21Model08.models ++ (MarkedKeysBatch011.Path21Model09.models ++ MarkedKeysBatch013.Path21Model10.models)) ++ (MarkedKeysBatch011.Path21Model11.models ++ (MarkedKeysBatch011.Path22Model00.models ++ MarkedKeysBatch013.Path22Model01.models)))) ++ (((MarkedKeysBatch013.Path22Model02.models ++ (MarkedKeysBatch004.Path22Model03.models ++ MarkedKeysBatch012.Path22Model04.models)) ++ (MarkedKeysBatch012.Path22Model05.models ++ (MarkedKeysBatch010.Path22Model06.models ++ MarkedKeysBatch007.Path22Model07.models))) ++ ((MarkedKeysBatch008.Path22Model08.models ++ (MarkedKeysBatch004.Path22Model09.models ++ MarkedKeysBatch008.Path22Model10.models)) ++ (MarkedKeysBatch004.Path22Model11.models ++ (MarkedKeysBatch007.Path23Model00.models ++ MarkedKeysBatch005.Path23Model01.models)))))))

theorem count_denials08 : ds08.length = 96 := by rfl

theorem valid08 : Valid.{u} bank08 :=
  of_exact_keys bank08 ds08 rfl

theorem placed_dispositions08 :
    DispositionBank.{u} ((FixedRows.Marked.table.rows.drop 8).take 4) := by
  intro i row listed
  apply ModelDisposition.markedResidual
  apply valid08
  rw [← placed08]
  exact List.mem_map.mpr ⟨(i,row), listed, rfl⟩

#print axioms count_denials08
#print axioms valid08
#print axioms placed_dispositions08

def bank16 : PaddingBank :=
  ⟨ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16.seeds, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16.rows1, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16.markedRows,
   ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16.stages, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16.seedsChecked, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16.rows1Checked⟩

theorem placed16 : (FixedRows.Marked.table.rows.drop 16 |>.take 4).map Prod.snd =
    bank16.seeds.toList := by rfl

#print axioms placed16

def ds16 : List DenialModel := ((((((MarkedKeysBatch002.Path28Model01.models ++ MarkedKeysBatch011.Path28Model02.models) ++ (MarkedKeysBatch002.Path28Model03.models ++ (MarkedKeysBatch004.Path28Model04.models ++ MarkedKeysBatch003.Path28Model05.models))) ++ ((MarkedKeysBatch013.Path28Model06.models ++ MarkedKeysBatch013.Path28Model07.models) ++ (MarkedKeysBatch013.Path28Model08.models ++ (MarkedKeysBatch011.Path28Model09.models ++ MarkedKeysBatch002.Path28Model10.models)))) ++ (((MarkedKeysBatch002.Path28Model11.models ++ MarkedKeysBatch001.Path29Model00.models) ++ (MarkedKeysBatch003.Path29Model01.models ++ (MarkedKeysBatch003.Path29Model02.models ++ MarkedKeysBatch002.Path29Model03.models))) ++ ((MarkedKeysBatch001.Path29Model04.models ++ MarkedKeysBatch001.Path29Model05.models) ++ (MarkedKeysBatch001.Path29Model06.models ++ (MarkedKeysBatch002.Path29Model07.models ++ MarkedKeysBatch001.Path29Model08.models))))) ++ ((((MarkedKeysBatch001.Path29Model09.models ++ MarkedKeysBatch003.Path29Model10.models) ++ (MarkedKeysBatch003.Path29Model11.models ++ (MarkedKeysBatch003.Path30Model00.models ++ MarkedKeysBatch001.Path30Model01.models))) ++ ((MarkedKeysBatch001.Path30Model02.models ++ MarkedKeysBatch001.Path30Model03.models) ++ (MarkedKeysBatch003.Path30Model04.models ++ (MarkedKeysBatch002.Path30Model05.models ++ MarkedKeysBatch001.Path30Model06.models)))) ++ (((MarkedKeysBatch002.Path30Model07.models ++ MarkedKeysBatch006.Path30Model08.models) ++ (MarkedKeysBatch006.Path30Model09.models ++ (MarkedKeysBatch002.Path30Model10.models ++ MarkedKeysBatch009.Path30Model11.models))) ++ ((MarkedKeysBatch006.Path31Model00.models ++ MarkedKeysBatch013.Path31Model01.models) ++ (MarkedKeysBatch013.Path31Model02.models ++ (MarkedKeysBatch013.Path31Model03.models ++ MarkedKeysBatch006.Path31Model04.models)))))) ++ (((((MarkedKeysBatch002.Path31Model05.models ++ MarkedKeysBatch014.Path31Model06.models) ++ (MarkedKeysBatch010.Path31Model07.models ++ (MarkedKeysBatch010.Path31Model08.models ++ MarkedKeysBatch002.Path31Model09.models))) ++ ((MarkedKeysBatch005.Path31Model10.models ++ MarkedKeysBatch010.Path31Model11.models) ++ (MarkedKeysBatch010.Path32Model00.models ++ (MarkedKeysBatch002.Path32Model01.models ++ MarkedKeysBatch003.Path32Model02.models)))) ++ (((MarkedKeysBatch003.Path32Model03.models ++ MarkedKeysBatch014.Path32Model04.models) ++ (MarkedKeysBatch003.Path32Model05.models ++ (MarkedKeysBatch003.Path32Model06.models ++ MarkedKeysBatch006.Path32Model07.models))) ++ ((MarkedKeysBatch003.Path32Model08.models ++ MarkedKeysBatch003.Path32Model09.models) ++ (MarkedKeysBatch005.Path32Model10.models ++ (MarkedKeysBatch006.Path32Model11.models ++ MarkedKeysBatch002.Path33Model00.models))))) ++ ((((MarkedKeysBatch004.Path33Model01.models ++ MarkedKeysBatch009.Path33Model02.models) ++ (MarkedKeysBatch009.Path33Model03.models ++ (MarkedKeysBatch009.Path33Model04.models ++ MarkedKeysBatch014.Path33Model05.models))) ++ ((MarkedKeysBatch006.Path33Model06.models ++ MarkedKeysBatch013.Path33Model07.models) ++ (MarkedKeysBatch013.Path33Model08.models ++ (MarkedKeysBatch013.Path33Model09.models ++ MarkedKeysBatch006.Path33Model10.models)))) ++ (((MarkedKeysBatch002.Path33Model11.models ++ MarkedKeysBatch008.Path34Model00.models) ++ (MarkedKeysBatch007.Path34Model01.models ++ (MarkedKeysBatch007.Path34Model02.models ++ MarkedKeysBatch002.Path34Model03.models))) ++ ((MarkedKeysBatch005.Path34Model04.models ++ (MarkedKeysBatch007.Path34Model05.models ++ MarkedKeysBatch007.Path34Model06.models)) ++ (MarkedKeysBatch002.Path34Model07.models ++ (MarkedKeysBatch008.Path34Model08.models ++ MarkedKeysBatch008.Path34Model09.models)))))))

theorem count_denials16 : ds16.length = 81 := by rfl

theorem valid16 : Valid.{u} bank16 :=
  of_exact_keys bank16 ds16 rfl

theorem placed_dispositions16 :
    DispositionBank.{u} ((FixedRows.Marked.table.rows.drop 16).take 4) := by
  intro i row listed
  apply ModelDisposition.markedResidual
  apply valid16
  rw [← placed16]
  exact List.mem_map.mpr ⟨(i,row), listed, rfl⟩

#print axioms count_denials16
#print axioms valid16
#print axioms placed_dispositions16

end MarkedAssembly
end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
