import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk2
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk3
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk4
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk5
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk6
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk7
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk8
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk9
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk10
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk11
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk12
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk13
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse5Chunk14

def erdos1011LP_s10a5l5_R127J101t4_sparse5 : List Erdos1011Row := erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk0 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk1 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk2 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk3 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk4 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk5 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk6 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk7 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk8 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk9 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk10 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk11 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk12 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk13 ++ (erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk14))))))))))))))

theorem erdos1011LP_s10a5l5_R127J101t4_sparse5_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a5l5_R127J101t4_sparse5) :
    r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 := by
  simp only [erdos1011LP_s10a5l5_R127J101t4_sparse5, List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk0_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk1_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk2_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk3_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk4_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk5_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk6_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk7_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk8_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk9_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk10_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk11_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk12_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk13_subset r hr
  · exact erdos1011LP_s10a5l5_R127J101t4_sparse5_chunk14_subset r hr
