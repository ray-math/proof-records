import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse12Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse12Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse12Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse12Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse12Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse12Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse12Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse12Chunk7

def erdos1011LP_s10a6l5star_R127J101t3_sparse12 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk7)))))))

theorem erdos1011LP_s10a6l5star_R127J101t3_sparse12_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t3_sparse12) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t3_sparse12, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t3_sparse12_chunk7_subset r hr
