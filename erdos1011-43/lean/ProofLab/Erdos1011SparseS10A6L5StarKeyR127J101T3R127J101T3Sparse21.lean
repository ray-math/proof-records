import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk7
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk8
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse21Chunk9

def erdos1011LP_s10a6l5star_R127J101t3_sparse21 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk7 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk8 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk9)))))))))

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse21_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse21) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t3_sparse21, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk7_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk8_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse21_chunk9_subset r hr
