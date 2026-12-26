import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk7
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk8
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk9
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse48Chunk10

def erdos1011LP_s10a6l5star_R127J101t3_sparse48 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk7 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk8 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk9 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk10))))))))))

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse48_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse48) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t3_sparse48, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk7_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk8_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk9_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse48_chunk10_subset r hr
