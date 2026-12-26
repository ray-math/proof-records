import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse62Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse62Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse62Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse62Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse62Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse62Chunk5
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse62Chunk6

def erdos1011LP_s10a5l5_R127J101t2_sparse62 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk2 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk3 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk4 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk5 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk6))))))

theorem erdos1011LP_s10a5l5_R127J101t2_sparse62_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse62) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  simp only [erdos1011LP_s10a5l5_R127J101t2_sparse62, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk5_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse62_chunk6_subset r hr
