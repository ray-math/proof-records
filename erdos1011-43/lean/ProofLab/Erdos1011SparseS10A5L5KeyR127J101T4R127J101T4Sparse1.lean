import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk5
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk6
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk7
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse1Chunk8

def erdos1011LP_s10a5l5_R127J101t4_sparse1 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk2 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk3 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk4 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk5 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk6 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk7 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk8))))))))

theorem erdos1011LP_s10a5l5_R127J101t4_sparse1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t4_sparse1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 := by
  simp only [erdos1011LP_s10a5l5_R127J101t4_sparse1, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk5_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk6_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk7_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse1_chunk8_subset r hr
