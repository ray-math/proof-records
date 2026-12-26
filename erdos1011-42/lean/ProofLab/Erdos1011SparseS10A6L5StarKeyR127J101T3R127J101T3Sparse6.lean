import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse6Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse6Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse6Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse6Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse6Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse6Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse6Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse6Chunk7

def erdos1011LP_s10a6l5star_R127J101t3_sparse6 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk7)))))))

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse6_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse6) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t3_sparse6, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse6_chunk7_subset r hr
