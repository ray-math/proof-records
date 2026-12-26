import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Sparse2Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Sparse2Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Sparse2Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Sparse2Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Sparse2Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Sparse2Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Sparse2Chunk6

def erdos1011LP_s10a6l5star_R509J229t2_sparse2 : List Erdos1011Row := erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk0 ++ (erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk1 ++ (erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk2 ++ (erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk3 ++ (erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk4 ++ (erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk5 ++ (erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk6))))))

theorem erdos1011LP_s10a6l5star_R509J229t2_sparse2_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R509J229t2_sparse2) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 := by
  simp only [erdos1011LP_s10a6l5star_R509J229t2_sparse2, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R509J229t2_sparse2_chunk6_subset r hr
