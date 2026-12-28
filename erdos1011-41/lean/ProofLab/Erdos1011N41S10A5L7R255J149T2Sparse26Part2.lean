import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part8 : List Erdos1011Row := [⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(902, (1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part8_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part8 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [987, 998, 1006, 1020, 1028, 1033, 1037, 1038, 1039, 1041, 1047, 1048] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part9 : List Erdos1011Row := [⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part9_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part9 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1055, 1066, 1075, 1081, 1097, 1102, 1103, 1104, 1106, 1107, 1108, 1109] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part10 : List Erdos1011Row := [⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part10_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part10 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1110, 1111, 1120, 1122, 1131, 1172, 1188, 1194, 1199, 1203, 1210, 1222] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part10, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part11 : List Erdos1011Row := [⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part11_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part11 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1233, 1241, 1246, 1263, 1268, 1272, 1279, 1291, 1301, 1313, 1352, 1353] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part11, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part8_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part9_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part10_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_part11_sub
end ProofLab.Erdos1011N41
