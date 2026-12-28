import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0Chunk0
import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0Chunk1
import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0Chunk2
import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0Chunk3
import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0Chunk4
import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0Chunk5
import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0Chunk6
import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0Chunk7

namespace ProofLab.Erdos1011N41

def erdos1011LP_n41_s10a5l9_R223J85t2_sparse0 : List Erdos1011Row := erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk0 ++ (erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk1 ++ (erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk2 ++ (erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk3 ++ (erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk4 ++ (erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk5 ++ (erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk6 ++ (erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk7)))))))

theorem erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_n41_s10a5l9_R223J85t2_sparse0) :
    r ∈ erdos1011LPRows 10 9 5 71 21 0 223 85 2 := by
  simp only [erdos1011LP_n41_s10a5l9_R223J85t2_sparse0, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk0_subset r hr
  · exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk1_subset r hr
  · exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk2_subset r hr
  · exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk3_subset r hr
  · exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk4_subset r hr
  · exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk5_subset r hr
  · exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk6_subset r hr
  · exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_chunk7_subset r hr

end ProofLab.Erdos1011N41
