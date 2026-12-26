import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse27Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse27Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse27Chunk2

def erdos1011LP_s10a5l5_R127J101t3_sparse27 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t3_sparse27_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse27_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse27_chunk2))

theorem erdos1011LP_s10a5l5_R127J101t3_sparse27_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse27) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  simp only [erdos1011LP_s10a5l5_R127J101t3_sparse27, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse27_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse27_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse27_chunk2_subset r hr
