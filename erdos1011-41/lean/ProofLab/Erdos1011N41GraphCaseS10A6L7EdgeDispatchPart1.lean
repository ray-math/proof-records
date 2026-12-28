import ProofLab.Erdos1011N41GraphCaseS10A6L7EdgeDispatchBase
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T7Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T8Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR439J149T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR471J149T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR471J149T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR445J389T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR431J393T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T5Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR471J405T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR501J405T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR501J405T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR501J405T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR447J405T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR447J405T3Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a6l7edge_context_dispatch_part1Types : List (Nat × Nat × Nat) := [(247, 149, 7), (247, 149, 8), (439, 149, 2), (471, 149, 2), (471, 149, 3), (501, 149, 2), (501, 149, 3), (501, 149, 4), (445, 389, 2), (431, 393, 2), (255, 149, 2), (255, 149, 3), (255, 149, 4), (255, 149, 5), (471, 405, 2), (501, 405, 2), (501, 405, 3), (501, 405, 4), (447, 405, 2), (447, 405, 3)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l7edge_context_dispatch_part1 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a6l7edge_context_dispatch_part1Types) : erdos1011_n41_s10a6l7edge_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A6L7EdgeClosed p.1 p.2.1 p.2.2 ∨ p = (503,405,2)
  simp only [erdos1011_n41_s10a6l7edge_context_dispatch_part1Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R247J149t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R247J149t8_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R439J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R471J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R471J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R501J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R501J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R501J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R445J389t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R431J393t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R255J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R255J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R255J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R255J149t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R471J405t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R501J405t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R501J405t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R501J405t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R447J405t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R447J405t3_infeasible
#print axioms erdos1011_n41_s10a6l7edge_context_dispatch_part1

end ProofLab.Erdos1011N41
