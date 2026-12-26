import ProofLab.Erdos1011SparseS10A5L5KeyR239J101T2R239J101T2Sparse0Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR239J101T2R239J101T2Sparse0Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR239J101T2R239J101T2Sparse0Chunk2

def erdos1011LP_s10a5l5_R239J101t2_sparse0 : List Erdos1011Row := erdos1011LP_s10a5l5_R239J101t2_sparse0_chunk0 ++ (erdos1011LP_s10a5l5_R239J101t2_sparse0_chunk1 ++ (erdos1011LP_s10a5l5_R239J101t2_sparse0_chunk2))

theorem erdos1011LP_s10a5l5_R239J101t2_sparse0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R239J101t2_sparse0) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 239 101 2 := by
  simp only [erdos1011LP_s10a5l5_R239J101t2_sparse0, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · exact erdos1011LP_s10a5l5_R239J101t2_sparse0_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R239J101t2_sparse0_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R239J101t2_sparse0_chunk2_subset r hr
