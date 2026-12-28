import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk5
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk6
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk7
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk8
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk9
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk10
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk11
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse15Chunk12

namespace ProofLab.Erdos1011N41

def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15 : List Erdos1011Row := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk12))))))))))))

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk0_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk1_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk2_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk3_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk4_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk5_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk6_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk7_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk8_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk9_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk10_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk11_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse15_chunk12_subset r hr

end ProofLab.Erdos1011N41
