import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk5
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk6
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk7
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk8
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk9
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse9Chunk10

namespace ProofLab.Erdos1011N41

def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9 : List Erdos1011Row := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk10))))))))))

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk0_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk1_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk2_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk3_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk4_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk5_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk6_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk7_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk8_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk9_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse9_chunk10_subset r hr

end ProofLab.Erdos1011N41
