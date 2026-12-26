import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse103Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse103Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse103Chunk2

def erdos1011LP_s10a5l5_R127J101t3_sparse103 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t3_sparse103_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse103_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse103_chunk2))

theorem erdos1011LP_s10a5l5_R127J101t3_sparse103_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse103) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  simp only [erdos1011LP_s10a5l5_R127J101t3_sparse103, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse103_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse103_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse103_chunk2_subset r hr
