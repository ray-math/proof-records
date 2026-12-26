import ProofLab.Erdos1011LPV2S8L7Batch3R247J149T3RowsChunk0
import ProofLab.Erdos1011LPV2S8L7Batch3R247J149T3RowsChunk1
import ProofLab.Erdos1011LPV2S8L7Batch3R247J149T3RowsChunk2
import ProofLab.Erdos1011LPV2S8L7Batch3R247J149T3RowsChunk3

/- One equality per representative type, to be checked by Lean. -/

def erdos1011LP_s8l7_R247J149t3_rows : List Erdos1011Row := erdos1011LP_s8l7_R247J149t3_rows_chunk0 ++ erdos1011LP_s8l7_R247J149t3_rows_chunk1 ++ erdos1011LP_s8l7_R247J149t3_rows_chunk2 ++ erdos1011LP_s8l7_R247J149t3_rows_chunk3

set_option maxRecDepth 65536 in
theorem erdos1011LP_s8l7_R247J149t3_rows_eq :
    erdos1011LP_s8l7_R247J149t3_rows = erdos1011LPRows 8 7 4 40 13 0 247 149 3 := by
  decide +kernel
