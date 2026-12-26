import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse2Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse2Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse2Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse2Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse2Chunk4

def erdos1011LP_s10a5l5_R255J229t2_sparse2 : List Erdos1011Row := erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk0 ++ (erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk1 ++ (erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk2 ++ (erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk3 ++ (erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk4))))

theorem erdos1011LP_s10a5l5_R255J229t2_sparse2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R255J229t2_sparse2) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 := by
  simp only [erdos1011LP_s10a5l5_R255J229t2_sparse2, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R255J229t2_sparse2_chunk4_subset r hr
