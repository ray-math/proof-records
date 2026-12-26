import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk7
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk8
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk9
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk10
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse34Chunk11

def erdos1011LP_s10a6l5star_R127J101t3_sparse34 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk7 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk8 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk9 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk10 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk11)))))))))))

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse34_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse34) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t3_sparse34, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk7_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk8_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk9_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk10_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse34_chunk11_subset r hr
