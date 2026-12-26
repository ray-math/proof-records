import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse59Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse59Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse59Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse59Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse59Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse59Chunk5

def erdos1011LP_s10a5l5_R127J101t3_sparse59 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk2 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk3 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk4 ++ (erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk5)))))

theorem erdos1011LP_s10a5l5_R127J101t3_sparse59_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t3_sparse59) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 := by
  simp only [erdos1011LP_s10a5l5_R127J101t3_sparse59, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t3_sparse59_chunk5_subset r hr
