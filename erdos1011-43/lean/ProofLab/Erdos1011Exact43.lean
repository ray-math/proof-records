import ProofLab.Erdos1011EightResidualBranch4342
import ProofLab.Erdos1011NineResidualBranch4342
import ProofLab.Erdos1011TenResidualBranch4342

theorem erdos1011_exact_43 :
    IsLeast (Erdos1011.thresholds 5 43) ((43 - 6)^2/4 + 6) :=
  Erdos1011.Five.exact_40_46_of_branches_8_9_10 (by norm_num) (by norm_num)
    erdos1011_eight_branch_43 erdos1011_nine_branch_43 erdos1011_ten_branch_43

#print axioms erdos1011_exact_43

