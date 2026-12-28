import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk5
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk6
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk7
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk8
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk9
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk10
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse8Chunk11

namespace ProofLab.Erdos1011N41

def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8 : List Erdos1011Row := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk7 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk8 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk9 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk10 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk11)))))))))))

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk0_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk1_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk2_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk3_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk4_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk5_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk6_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk7_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk8_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk9_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk10_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse8_chunk11_subset r hr

end ProofLab.Erdos1011N41
