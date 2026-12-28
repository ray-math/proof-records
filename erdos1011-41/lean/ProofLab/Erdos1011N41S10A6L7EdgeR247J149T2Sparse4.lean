import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk5
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk6
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk7
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk8
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk9
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk10
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk11
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk12
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk13
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse4Chunk14

namespace ProofLab.Erdos1011N41

def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4 : List Erdos1011Row := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk11 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk12 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk13 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk14))))))))))))))

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk0_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk1_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk2_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk3_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk4_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk5_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk6_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk7_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk8_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk9_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk10_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk11_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk12_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk13_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse4_chunk14_subset r hr

end ProofLab.Erdos1011N41
