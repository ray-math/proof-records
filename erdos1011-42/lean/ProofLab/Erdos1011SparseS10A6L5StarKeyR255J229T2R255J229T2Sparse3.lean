import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse3Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse3Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse3Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse3Chunk3

def erdos1011LP_s10a6l5star_R255J229t2_sparse3 : List Erdos1011Row := erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk0 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk1 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk2 ++ (erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk3)))

theorem erdos1011LP_s10a6l5star_R255J229t2_sparse3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R255J229t2_sparse3) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 := by
  simp only [erdos1011LP_s10a6l5star_R255J229t2_sparse3, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R255J229t2_sparse3_chunk3_subset r hr
