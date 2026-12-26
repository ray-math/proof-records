import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk7
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse0Chunk8

def erdos1011LP_s10a6l5star_R255J229t2_sparse0 : List Erdos1011Row := erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk0 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk1 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk2 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk3 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk4 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk5 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk6 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk7 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk8))))))))

theorem erdos1011LP_s10a6l5star_R255J229t2_sparse0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R255J229t2_sparse0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 := by
  simp only [erdos1011LP_s10a6l5star_R255J229t2_sparse0, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk7_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse0_chunk8_subset r hr
