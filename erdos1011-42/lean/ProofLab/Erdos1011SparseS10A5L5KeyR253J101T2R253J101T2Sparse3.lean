import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk5
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk6
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk7
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk8
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk9
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T2R253J101T2Sparse3Chunk10

def erdos1011LP_s10a5l5_R253J101t2_sparse3 : List Erdos1011Row := erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk0 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk1 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk2 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk3 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk4 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk5 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk6 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk7 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk8 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk9 ++ (erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk10))))))))))

theorem erdos1011LP_s10a5l5_R253J101t2_sparse3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R253J101t2_sparse3) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 2 := by
  simp only [erdos1011LP_s10a5l5_R253J101t2_sparse3, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk5_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk6_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk7_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk8_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk9_subset r hr
  · exact erdos1011LP_s10a5l5_R253J101t2_sparse3_chunk10_subset r hr
