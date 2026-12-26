import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse50Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse50Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse50Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse50Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse50Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse50Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse50Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse50Chunk7

def erdos1011LP_s10a6l5star_R127J101t3_sparse50 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk7)))))))

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse50_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse50) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t3_sparse50, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse50_chunk7_subset r hr
