import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk7
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse49Chunk8

def erdos1011LP_s10a6l5star_R127J101t2_sparse49 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk7 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk8))))))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse49_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse49) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse49, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk7_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse49_chunk8_subset r hr
