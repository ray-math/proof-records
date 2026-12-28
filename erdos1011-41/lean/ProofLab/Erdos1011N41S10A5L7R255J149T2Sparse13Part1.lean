import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part4 : List Erdos1011Row := [⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part4_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [985, 995, 996, 997, 1028, 1034, 1037, 1038, 1051, 1052, 1053, 1076] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part5 : List Erdos1011Row := [⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(910, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(934, (1 : Int)), (16, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part5_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part5 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1077, 1078, 1090, 1102, 1103, 1105, 1128, 1131, 1197, 1199, 1200, 1241] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part6 : List Erdos1011Row := [⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (388, (1 : Int)), (420, (1 : Int)), (505, (2 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (676, (1 : Int)), (761, (2 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (889, (2 : Int)), (900, (3 : Int)), (902, (2 : Int)), (908, (2 : Int)), (910, (1 : Int)), (932, (3 : Int)), (934, (2 : Int)), (940, (2 : Int)), (942, (1 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (388, (1 : Int)), (420, (1 : Int)), (505, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (676, (1 : Int)), (761, (1 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (889, (1 : Int)), (900, (3 : Int)), (902, (2 : Int)), (908, (2 : Int)), (910, (1 : Int)), (932, (3 : Int)), (934, (2 : Int)), (940, (2 : Int)), (942, (1 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part6_eq : erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 255 149 2) [1245, 1247, 1263, 1266, 1267, 1269, 1444, 1445, 1605, 1608, 1609, 1610] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part4_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part5_sub
#print axioms erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_part6_sub
end ProofLab.Erdos1011N41
