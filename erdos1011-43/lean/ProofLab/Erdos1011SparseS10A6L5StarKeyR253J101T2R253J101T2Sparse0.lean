import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Sparse0Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Sparse0Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Sparse0Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Sparse0Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Sparse0Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Sparse0Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Sparse0Chunk6

def erdos1011LP_s10a6l5star_R253J101t2_sparse0 : List Erdos1011Row := erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk0 ++ (erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk1 ++ (erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk2 ++ (erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk3 ++ (erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk4 ++ (erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk5 ++ (erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk6))))))

theorem erdos1011LP_s10a6l5star_R253J101t2_sparse0_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R253J101t2_sparse0) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 253 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R253J101t2_sparse0, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R253J101t2_sparse0_chunk6_subset r hr
