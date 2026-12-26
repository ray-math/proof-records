import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse55Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse55Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse55Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse55Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse55Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse55Chunk5

def erdos1011LP_s10a6l5star_R127J101t2_sparse55 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk5)))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse55_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse55) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse55, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse55_chunk5_subset r hr
