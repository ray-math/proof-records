import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse107Chunk0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse107Chunk1
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse107Chunk2
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse107Chunk3
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse107Chunk4
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse107Chunk5
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse107Chunk6
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse107Chunk7

def erdos1011LP_s10a6l5star_R127J101t2_sparse107 : List Erdos1011Row := erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk0 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk1 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk2 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk3 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk4 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk5 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk6 ++ (erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk7)))))))

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse107_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse107) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  simp only [erdos1011LP_s10a6l5star_R127J101t2_sparse107, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk0_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk1_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk2_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk3_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk4_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk5_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk6_subset r hr
  · exact erdos1011LP_s10a6l5star_R127J101t2_sparse107_chunk7_subset r hr
