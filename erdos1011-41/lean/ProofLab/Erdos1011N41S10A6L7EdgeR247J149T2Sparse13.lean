import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13Chunk0
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13Chunk1
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13Chunk2
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13Chunk3
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13Chunk4
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13Chunk5
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13Chunk6
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse13Chunk7

namespace ProofLab.Erdos1011N41

def erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13 : List Erdos1011Row := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk0 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk1 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk2 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk3 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk4 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk5 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk6 ++ (erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk7)))))))

theorem erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13) :
    r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 := by
  simp only [erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk0_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk1_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk2_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk3_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk4_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk5_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk6_subset r hr
  · exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse13_chunk7_subset r hr

end ProofLab.Erdos1011N41
