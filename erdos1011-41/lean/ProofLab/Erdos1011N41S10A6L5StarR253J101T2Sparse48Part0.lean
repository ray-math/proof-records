import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (7, (1 : Int)), (27, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part0_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [0, 1, 4, 5, 8, 12, 15, 36, 38, 39, 64, 67] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part1 : List Erdos1011Row := [⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(622, (1 : Int)), (13, (-1 : Int)), (19, (-1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(630, (1 : Int)), (14, (-1 : Int)), (19, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part1_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [85, 86, 129, 532, 534, 538, 761, 762, 1157, 1160, 1163, 1165] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part2 : List Erdos1011Row := [⟨[(49, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part2_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1170, 1172, 1175, 1229, 1387, 1388, 1531, 1770, 1777, 1778, 1779, 1788] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part3 : List Erdos1011Row := [⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part3_eq : erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 2) [1789, 1801, 1803, 1806, 1810, 1812, 1814, 1824, 1825, 2055, 2154, 2156] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part0_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part1_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part2_sub
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t2_sparse48_part3_sub
end ProofLab.Erdos1011N41
