import ProofLab.Erdos1011LPV2S8L7Batch3R159J149T2RowsChunk0
import ProofLab.Erdos1011LPV2S8L7Batch3R159J149T2RowsChunk1
import ProofLab.Erdos1011LPV2S8L7Batch3R159J149T2RowsChunk2
import ProofLab.Erdos1011LPV2S8L7Batch3R159J149T2RowsChunk3

/- One equality per representative type, to be checked by Lean. -/

def erdos1011LP_s8l7_R159J149t2_rows : List Erdos1011Row := erdos1011LP_s8l7_R159J149t2_rows_chunk0 ++ erdos1011LP_s8l7_R159J149t2_rows_chunk1 ++ erdos1011LP_s8l7_R159J149t2_rows_chunk2 ++ erdos1011LP_s8l7_R159J149t2_rows_chunk3

set_option maxRecDepth 65536 in
theorem erdos1011LP_s8l7_R159J149t2_rows_eq :
    erdos1011LP_s8l7_R159J149t2_rows = erdos1011LPRows 8 7 4 40 13 0 159 149 2 := by
  decide +kernel
