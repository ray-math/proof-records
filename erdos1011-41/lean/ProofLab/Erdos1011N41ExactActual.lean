import ProofLab.Erdos1011Exact4046
import ProofLab.Erdos1011N41EightResidualBranch
import ProofLab.Erdos1011N41NineResidualBranchActual
import ProofLab.Erdos1011N41TenResidualBranchConditional
import ProofLab.Erdos1011N41GraphCaseS10A6L5StarPulled

namespace ProofLab.Erdos1011N41

theorem erdos1011_ten_branch_41_actual : Erdos1011.Five.ResidualBranchBound 41 10 :=
  erdos1011_ten_branch_41_of_last_graph (@erdos1011_n41_s10a6l5star_pulled_bound)

theorem erdos1011_exact_41 :
    IsLeast (Erdos1011.thresholds 5 41) ((41 - 6)^2 / 4 + 6) :=
  Erdos1011.Five.exact_40_46_of_branches_8_9_10
    (by norm_num) (by norm_num) erdos1011_eight_branch_41
    erdos1011_nine_branch_41_actual erdos1011_ten_branch_41_actual

#print axioms erdos1011_ten_branch_41_actual
#print axioms erdos1011_exact_41
end ProofLab.Erdos1011N41
