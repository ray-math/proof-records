import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse50Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse50Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse50Chunk2

def erdos1011LP_s10a5l5_R127J101t2_sparse50 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t2_sparse50_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse50_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse50_chunk2))

theorem erdos1011LP_s10a5l5_R127J101t2_sparse50_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse50) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  simp only [erdos1011LP_s10a5l5_R127J101t2_sparse50, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse50_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse50_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse50_chunk2_subset r hr
