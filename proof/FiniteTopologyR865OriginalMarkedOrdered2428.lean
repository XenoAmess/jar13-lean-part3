module

public import FiniteTopologyR865FourRoofMarkedAssembly
public import ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch011
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch013
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch015
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch014
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch006
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch008
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch005
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch001
public import ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch002
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch003
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch009
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch007
public import FiniteTopologyR865FourRoofMarkedMarkedKeysBatch010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace MarkedAssembly
open RoutedIndex RigidElevenPaddingDenials ThirteenExceptionalTenCoreMarkCheck

def bank24 : PaddingBank :=
  ⟨ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24.seeds, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24.rows1, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24.markedRows,
   ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24.stages, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24.seedsChecked, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24.rows1Checked⟩

theorem placed24 : (FixedRows.Marked.table.rows.drop 24 |>.take 4).map Prod.snd =
    bank24.seeds.toList := by rfl

#print axioms placed24

def ds24 : List DenialModel := ((((MarkedKeysBatch011.Path36Model08.models ++ (MarkedKeysBatch011.Path36Model09.models ++ MarkedKeysBatch011.Path36Model10.models)) ++ ((MarkedKeysBatch011.Path36Model11.models ++ MarkedKeysBatch011.Path37Model00.models) ++ (MarkedKeysBatch011.Path37Model01.models ++ MarkedKeysBatch013.Path37Model02.models))) ++ ((MarkedKeysBatch015.Path37Model03.models ++ (MarkedKeysBatch014.Path37Model04.models ++ MarkedKeysBatch013.Path37Model05.models)) ++ ((MarkedKeysBatch013.Path37Model06.models ++ MarkedKeysBatch013.Path37Model07.models) ++ (MarkedKeysBatch015.Path37Model08.models ++ MarkedKeysBatch015.Path37Model09.models)))) ++ (((MarkedKeysBatch015.Path37Model10.models ++ (MarkedKeysBatch013.Path37Model11.models ++ MarkedKeysBatch015.Path38Model00.models)) ++ ((MarkedKeysBatch014.Path38Model01.models ++ MarkedKeysBatch013.Path38Model02.models) ++ (MarkedKeysBatch013.Path38Model03.models ++ MarkedKeysBatch006.Path38Model04.models))) ++ ((MarkedKeysBatch008.Path38Model05.models ++ (MarkedKeysBatch005.Path38Model06.models ++ MarkedKeysBatch005.Path38Model07.models)) ++ ((MarkedKeysBatch005.Path38Model08.models ++ FiniteTopology.R865OriginalElevenRoofFour.MarkedSourceRoutes.Path38Model09.models) ++ (MarkedKeysBatch005.Path38Model10.models ++ MarkedKeysBatch008.Path38Model11.models)))))

theorem count_denials24 : ds24.length = 28 := by rfl

theorem valid24 : Valid.{u} bank24 :=
  of_exact_keys bank24 ds24 rfl

theorem placed_dispositions24 :
    DispositionBank.{u} ((FixedRows.Marked.table.rows.drop 24).take 4) := by
  intro i row listed
  apply ModelDisposition.markedResidual
  apply valid24
  rw [← placed24]
  exact List.mem_map.mpr ⟨(i,row), listed, rfl⟩

#print axioms count_denials24
#print axioms valid24
#print axioms placed_dispositions24

def bank28 : PaddingBank :=
  ⟨ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28.seeds, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28.rows1, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28.markedRows,
   ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28.stages, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28.seedsChecked, ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28.rows1Checked⟩

theorem placed28 : (FixedRows.Marked.table.rows.drop 28 |>.take 4).map Prod.snd =
    bank28.seeds.toList := by rfl

#print axioms placed28

def ds28 : List DenialModel := (((((MarkedKeysBatch001.Path39Model00.models ++ MarkedKeysBatch001.Path39Model01.models) ++ (MarkedKeysBatch002.Path39Model02.models ++ (MarkedKeysBatch002.Path39Model03.models ++ MarkedKeysBatch005.Path39Model04.models))) ++ ((MarkedKeysBatch002.Path39Model05.models ++ MarkedKeysBatch002.Path39Model06.models) ++ (MarkedKeysBatch005.Path39Model07.models ++ (MarkedKeysBatch003.Path39Model08.models ++ MarkedKeysBatch003.Path39Model09.models)))) ++ (((MarkedKeysBatch001.Path39Model10.models ++ MarkedKeysBatch001.Path39Model11.models) ++ (MarkedKeysBatch001.Path40Model00.models ++ (MarkedKeysBatch001.Path40Model01.models ++ MarkedKeysBatch003.Path40Model02.models))) ++ ((MarkedKeysBatch003.Path40Model03.models ++ (MarkedKeysBatch001.Path40Model04.models ++ MarkedKeysBatch001.Path40Model05.models)) ++ (MarkedKeysBatch008.Path40Model06.models ++ (MarkedKeysBatch008.Path40Model07.models ++ MarkedKeysBatch008.Path40Model08.models))))) ++ ((((MarkedKeysBatch009.Path40Model09.models ++ MarkedKeysBatch005.Path40Model10.models) ++ (MarkedKeysBatch003.Path40Model11.models ++ (MarkedKeysBatch006.Path41Model00.models ++ MarkedKeysBatch007.Path41Model01.models))) ++ ((MarkedKeysBatch011.Path41Model02.models ++ (MarkedKeysBatch010.Path41Model03.models ++ MarkedKeysBatch011.Path41Model04.models)) ++ (MarkedKeysBatch011.Path41Model05.models ++ (MarkedKeysBatch011.Path41Model06.models ++ MarkedKeysBatch013.Path41Model07.models)))) ++ (((MarkedKeysBatch011.Path41Model08.models ++ MarkedKeysBatch011.Path41Model09.models) ++ (MarkedKeysBatch013.Path41Model10.models ++ (MarkedKeysBatch011.Path41Model11.models ++ MarkedKeysBatch013.Path42Model00.models))) ++ ((MarkedKeysBatch013.Path42Model01.models ++ (MarkedKeysBatch015.Path42Model02.models ++ MarkedKeysBatch009.Path42Model03.models)) ++ (MarkedKeysBatch010.Path42Model04.models ++ (MarkedKeysBatch014.Path42Model05.models ++ MarkedKeysBatch013.Path42Model06.models))))))

theorem count_denials28 : ds28.length = 43 := by rfl

theorem valid28 : Valid.{u} bank28 :=
  of_exact_keys bank28 ds28 rfl

theorem placed_dispositions28 :
    DispositionBank.{u} ((FixedRows.Marked.table.rows.drop 28).take 4) := by
  intro i row listed
  apply ModelDisposition.markedResidual
  apply valid28
  rw [← placed28]
  exact List.mem_map.mpr ⟨(i,row), listed, rfl⟩

#print axioms count_denials28
#print axioms valid28
#print axioms placed_dispositions28

end MarkedAssembly
end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
