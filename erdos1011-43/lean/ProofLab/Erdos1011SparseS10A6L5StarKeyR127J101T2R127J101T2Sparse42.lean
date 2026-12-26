import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk7
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk8
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk9
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse42Chunk10

def erdos1011LP_s10a6l5star_R127J101t2_sparse42 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk7 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk8 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk9 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk10))))))))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse42_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse42) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse42, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk7_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk8_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk9_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse42_chunk10_subset r hr
