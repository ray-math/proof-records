import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse10Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse10Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse10Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse10Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse10Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse10Chunk5
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse10Chunk6
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse10Chunk7

def erdos1011LP_s10a5l5_R127J101t2_sparse10 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk2 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk3 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk4 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk5 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk6 ++ (erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk7)))))))

theorem erdos1011LP_s10a5l5_R127J101t2_sparse10_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t2_sparse10) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 := by
  simp only [erdos1011LP_s10a5l5_R127J101t2_sparse10, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk5_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk6_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t2_sparse10_chunk7_subset r hr
