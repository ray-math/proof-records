import ProofLab.Erdos1011SparseS10A5L5KeyR253J229T2R253J229T2Sparse0Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR253J229T2R253J229T2Sparse0Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR253J229T2R253J229T2Sparse0Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR253J229T2R253J229T2Sparse0Chunk3

def erdos1011LP_s10a5l5_R253J229t2_sparse0 : List Erdos1011Row := erdos1011LP_s10a5l5_R253J229t2_sparse0_chunk0 ++ (erdos1011LP_s10a5l5_R253J229t2_sparse0_chunk1 ++ (erdos1011LP_s10a5l5_R253J229t2_sparse0_chunk2 ++ (erdos1011LP_s10a5l5_R253J229t2_sparse0_chunk3)))

theorem erdos1011LP_s10a5l5_R253J229t2_sparse0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J229t2_sparse0) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 229 2 := by
  simp only [erdos1011LP_s10a5l5_R253J229t2_sparse0, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R253J229t2_sparse0_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R253J229t2_sparse0_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R253J229t2_sparse0_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R253J229t2_sparse0_chunk3_subset r hr
