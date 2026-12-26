import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse7Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse7Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse7Chunk2

def erdos1011LP_s10a5l5_R127J101t3_sparse7 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t3_sparse7_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse7_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse7_chunk2))

theorem erdos1011LP_s10a5l5_R127J101t3_sparse7_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse7) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  simp only [erdos1011LP_s10a5l5_R127J101t3_sparse7, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse7_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse7_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse7_chunk2_subset r hr
