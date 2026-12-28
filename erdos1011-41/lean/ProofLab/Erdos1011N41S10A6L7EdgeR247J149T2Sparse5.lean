import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk5
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk6
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk7
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse5Chunk8

namespace ProofLab.Erdos1011N41

def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5 : List Erdos1011Row := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk8))))))))

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk0_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk1_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk2_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk3_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk4_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk5_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk6_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk7_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse5_chunk8_subset r hr

end ProofLab.Erdos1011N41
