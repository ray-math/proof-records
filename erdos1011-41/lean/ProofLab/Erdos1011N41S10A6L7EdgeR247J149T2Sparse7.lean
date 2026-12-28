import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk5
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk6
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk7
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk8
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk9
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk10
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk11
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk12
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse7Chunk13

namespace ProofLab.Erdos1011N41

def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7 : List Erdos1011Row := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk12 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk13)))))))))))))

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk0_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk1_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk2_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk3_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk4_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk5_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk6_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk7_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk8_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk9_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk10_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk11_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk12_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse7_chunk13_subset r hr

end ProofLab.Erdos1011N41
