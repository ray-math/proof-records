import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse89Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse89Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse89Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse89Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse89Chunk4

def erdos1011LP_s10a5l5_R127J101t2_sparse89 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk2 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk3 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk4))))

theorem erdos1011LP_s10a5l5_R127J101t2_sparse89_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse89) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  simp only [erdos1011LP_s10a5l5_R127J101t2_sparse89, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse89_chunk4_subset r hr
