import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse4Chunk0
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse4Chunk1
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse4Chunk2
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse4Chunk3
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse4Chunk4
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse4Chunk5
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse4Chunk6

def erdos1011LP_s10a7l5edge_R255J229t2_sparse4 : List Erdos1011Row := erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk0 ++ (erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk1 ++ (erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk2 ++ (erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk3 ++ (erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk4 ++ (erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk5 ++ (erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk6))))))

theorem erdos1011LP_s10a7l5edge_R255J229t2_sparse4_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a7l5edge_R255J229t2_sparse4) :
    r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 := by
  simp only [erdos1011LP_s10a7l5edge_R255J229t2_sparse4, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk0_subset r hr
  · exact erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk1_subset r hr
  · exact erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk2_subset r hr
  · exact erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk3_subset r hr
  · exact erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk4_subset r hr
  · exact erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk5_subset r hr
  · exact erdos1011LP_s10a7l5edge_R255J229t2_sparse4_chunk6_subset r hr
