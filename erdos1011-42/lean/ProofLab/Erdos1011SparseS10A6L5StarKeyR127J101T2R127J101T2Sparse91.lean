import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse91Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse91Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse91Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse91Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse91Chunk4

def erdos1011LP_s10a6l5star_R127J101t2_sparse91 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk4))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse91_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse91) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse91, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse91_chunk4_subset r hr
