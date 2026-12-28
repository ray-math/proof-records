import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part8 : List Erdos1011Row := [⟨[(25, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part8_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part8 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [628, 629, 635, 636, 637, 638, 640, 644, 675, 676, 689, 703] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part8, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part9 : List Erdos1011Row := [⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(142, (1 : Int)), (185, (2 : Int)), (268, (1 : Int)), (396, (1 : Int)), (622, (1 : Int)), (633, (2 : Int)), (646, (1 : Int)), (649, (2 : Int)), (653, (2 : Int)), (654, (3 : Int)), (681, (2 : Int)), (685, (2 : Int)), (693, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (748, (1 : Int)), (772, (1 : Int)), (780, (3 : Int)), (876, (1 : Int)), (900, (1 : Int)), (908, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(185, (2 : Int)), (633, (2 : Int)), (649, (2 : Int)), (653, (2 : Int)), (654, (2 : Int)), (681, (2 : Int)), (685, (2 : Int)), (693, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (780, (2 : Int)), (908, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part9_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part9 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [705, 722, 723, 724, 725, 726, 743, 768, 782, 914, 935, 1035] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part9, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part10 : List Erdos1011Row := [⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part10_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part10 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [1036, 1038, 1040] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part10_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part10, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part11 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (4, (-1 : Int)), (6, (-1 : Int)), (17, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int)), (174, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (264, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (374, (1 : Int)), (422, (1 : Int)), (430, (1 : Int)), (438, (1 : Int)), (630, (1 : Int)), (678, (1 : Int)), (686, (1 : Int)), (694, (1 : Int)), (741, (1 : Int)), (744, (1 : Int)), (745, (1 : Int)), (749, (1 : Int)), (756, (1 : Int)), (757, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (761, (1 : Int)), (773, (1 : Int)), (776, (1 : Int)), (777, (1 : Int)), (781, (1 : Int)), (886, (1 : Int)), (934, (1 : Int)), (942, (1 : Int)), (950, (1 : Int))], none, some (30 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part11_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part11, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part11,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 0, 2, 0, 1, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part8_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part9_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part10_sub
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse0_part11_sub
end ProofLab.Erdos1011N41
