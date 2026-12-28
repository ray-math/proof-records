import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part4 : List Erdos1011Row := [⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part4_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part4 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [387, 389, 416, 418, 425, 436, 444, 446, 447, 521, 522, 530] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part4, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part5 : List Erdos1011Row := [⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part5_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part5 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [531, 532, 539, 545, 546, 547, 568, 590, 599, 600, 601, 625] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part5, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part6 : List Erdos1011Row := [⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(782, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part6_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part6 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [636, 637, 640, 642, 652, 655, 674, 676, 689, 703, 704, 708] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part6, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part7 : List Erdos1011Row := [⟨[(25, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(142, (2 : Int)), (268, (2 : Int)), (396, (2 : Int)), (622, (2 : Int)), (646, (2 : Int)), (654, (4 : Int)), (697, (2 : Int)), (748, (2 : Int)), (772, (2 : Int)), (780, (4 : Int)), (782, (2 : Int)), (876, (2 : Int)), (900, (2 : Int)), (908, (4 : Int)), (910, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-14 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part7_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part7 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [714, 723, 724, 730, 735, 743, 757, 768, 783, 895, 1035, 1036] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part7, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part4_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part5_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part6_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse2_part7_sub
end ProofLab.Erdos1011N41
