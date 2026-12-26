import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse3Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse3Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse3Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse3Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse3Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse3Chunk5
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse3Chunk6
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse3Chunk7

def erdos1011LP_s10a5l5_R127J101t4_sparse3 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk2 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk3 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk4 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk5 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk6 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk7)))))))

theorem erdos1011LP_s10a5l5_R127J101t4_sparse3_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t4_sparse3) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 := by
  simp only [erdos1011LP_s10a5l5_R127J101t4_sparse3, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk5_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk6_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse3_chunk7_subset r hr
