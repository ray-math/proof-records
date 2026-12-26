import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse111Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse111Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse111Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse111Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse111Chunk4

def erdos1011LP_s10a6l5star_R127J101t2_sparse111 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk4))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse111_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse111) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse111, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse111_chunk4_subset r hr
