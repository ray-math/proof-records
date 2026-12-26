import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk7
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse36Chunk8

def erdos1011LP_s10a6l5star_R127J101t2_sparse36 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk7 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk8))))))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse36_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse36) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse36, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk7_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse36_chunk8_subset r hr
