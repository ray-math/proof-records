import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse126Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse126Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse126Chunk2

def erdos1011LP_s10a6l5star_R127J101t2_sparse126 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse126_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse126_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse126_chunk2))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse126_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse126) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse126, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse126_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse126_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse126_chunk2_subset r hr
