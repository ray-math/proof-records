import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk5
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk6
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk7
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk8
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk9
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk10
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse0Chunk11

def erdos1011LP_s10a5l5_R127J101t3_sparse0 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk2 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk3 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk4 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk5 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk6 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk7 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk8 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk9 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk10 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk11)))))))))))

theorem erdos1011LP_s10a5l5_R127J101t3_sparse0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse0) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  simp only [erdos1011LP_s10a5l5_R127J101t3_sparse0, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk5_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk6_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk7_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk8_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk9_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk10_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse0_chunk11_subset r hr
