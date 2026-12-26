import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1Chunk5
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1Chunk6
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1Chunk7

def erdos1011LP_s10a5l5_R253J101t3_sparse1 : List Erdos1011Row := erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk0 ++ (erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk1 ++ (erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk2 ++ (erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk3 ++ (erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk4 ++ (erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk5 ++ (erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk6 ++ (erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk7)))))))

theorem erdos1011LP_s10a5l5_R253J101t3_sparse1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t3_sparse1) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 := by
  simp only [erdos1011LP_s10a5l5_R253J101t3_sparse1, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk5_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk6_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t3_sparse1_chunk7_subset r hr
