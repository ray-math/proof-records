import ProofLab.Erdos1011S8L5TypeDispatchConditional
import ProofLab.Erdos1011SparseS8L5Dec25Batch01
import ProofLab.Erdos1011SparseS8L5Dec25Batch02
import ProofLab.Erdos1011SparseS8L5Dec25Batch03
import ProofLab.Erdos1011SparseS8L5Dec25Batch04
import ProofLab.Erdos1011SparseS8L5Dec25Batch05
import ProofLab.Erdos1011SparseS8L5Dec25Batch06
import ProofLab.Erdos1011SparseS8L5Dec25Batch07
import ProofLab.Erdos1011SparseS8L5Dec25Batch08
import ProofLab.Erdos1011SparseS8L5Dec25Batch09
import ProofLab.Erdos1011SparseS8L5Dec25Batch10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011_s8l5_missing_dispatch :
    ∀ k ∈ erdos1011S8L5MissingTypes, erdos1011OrdinaryS8L5Closed k.1 k.2.1 k.2.2 := by
  intro k hk
  simp only [erdos1011S8L5MissingTypes,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst k
    exact erdos1011_lp_s8l5_R109J37t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R109J37t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R63J37t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R63J37t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R63J37t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R63J37t5_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R63J37t6_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R63J37t7_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J37t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J37t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J37t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R125J37t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R125J37t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R125J37t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R237J37t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J97t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J97t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R119J97t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R119J97t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J37t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J37t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J97t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J97t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J97t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R103J101t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J101t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J101t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J101t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R111J101t5_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R231J101t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R125J101t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R125J101t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R125J101t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R125J101t5_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R125J101t6_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R237J101t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R237J101t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J101t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J101t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J101t5_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J101t6_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R127J101t7_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R239J101t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R239J101t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R239J101t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R253J101t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R253J101t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R239J225t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R247J225t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R255J225t1_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R231J229t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R231J229t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R239J229t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R239J229t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R239J229t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R253J229t2_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R253J229t3_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R253J229t4_infeasible
  · subst k
    exact erdos1011_lp_s8l5_R255J229t1_infeasible

#print axioms erdos1011_s8l5_missing_dispatch
