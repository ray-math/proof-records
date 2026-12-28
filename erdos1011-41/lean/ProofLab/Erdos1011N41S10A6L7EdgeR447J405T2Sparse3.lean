import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0 : List Erdos1011Row := [⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(548, (1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0_eq : erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 447 405 2) [121, 567, 607, 608, 629, 630] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3 : List Erdos1011Row := erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3, r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0 at hr
  exact erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_part0_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse3_subset
end ProofLab.Erdos1011N41
