import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse79Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse79Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse79Chunk2

def erdos1011LP_s10a6l5star_R127J101t2_sparse79 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse79_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse79_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse79_chunk2))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse79_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse79) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse79, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse79_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse79_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse79_chunk2_subset r hr
