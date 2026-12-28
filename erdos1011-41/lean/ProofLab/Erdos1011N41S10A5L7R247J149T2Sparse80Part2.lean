import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part8 : List Erdos1011Row := [⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(870, (1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part8_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [942, 967, 970, 979, 987, 995, 998, 1008, 1022, 1029, 1031, 1038] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part9 : List Erdos1011Row := [⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part9_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1039, 1063, 1075, 1076, 1078, 1081, 1092, 1093, 1094, 1102, 1103, 1104] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part10 : List Erdos1011Row := [⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part10_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1120, 1125, 1129, 1131, 1145, 1174, 1188, 1197, 1199, 1200, 1203, 1210] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part11 : List Erdos1011Row := [⟨[(37, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part11_eq : erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 247 149 2) [1214, 1222, 1236, 1241, 1242, 1245, 1246, 1266, 1267, 1269, 1279, 1291] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R247J149t2_sparse80_part11_sub
end ProofLab.Erdos1011N41
