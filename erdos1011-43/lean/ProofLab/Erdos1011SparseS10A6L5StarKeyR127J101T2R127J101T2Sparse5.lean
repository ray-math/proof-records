import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse5Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse5Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse5Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse5Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse5Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse5Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse5Chunk6

def erdos1011LP_s10a6l5star_R127J101t2_sparse5 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk6))))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse5) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse5, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse5_chunk6_subset r hr
