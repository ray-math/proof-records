import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse36Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse36Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse36Chunk2

def erdos1011LP_s10a6l5star_R127J101t3_sparse36 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t3_sparse36_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse36_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse36_chunk2))

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse36_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse36) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t3_sparse36, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse36_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse36_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse36_chunk2_subset r hr
