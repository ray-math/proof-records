import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse30Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse30Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse30Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse30Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse30Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse30Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse30Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse30Chunk7

def erdos1011LP_s10a6l5star_R127J101t2_sparse30 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk7)))))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse30_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse30) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse30, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse30_chunk7_subset r hr
