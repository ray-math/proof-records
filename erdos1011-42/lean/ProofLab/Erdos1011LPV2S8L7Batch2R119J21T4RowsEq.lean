import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T4RowsChunk0
import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T4RowsChunk1
import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T4RowsChunk2
import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T4RowsChunk3

/- One equality per representative type, to be checked by Lean. -/

def erdos1011LP_s8l7_R119J21t4_rows : List Erdos1011Row := erdos1011LP_s8l7_R119J21t4_rows_chunk0 ++ erdos1011LP_s8l7_R119J21t4_rows_chunk1 ++ erdos1011LP_s8l7_R119J21t4_rows_chunk2 ++ erdos1011LP_s8l7_R119J21t4_rows_chunk3

set_option maxRecDepth 65536 in
theorem erdos1011LP_s8l7_R119J21t4_rows_eq :
    erdos1011LP_s8l7_R119J21t4_rows = erdos1011LPRows 8 7 4 40 13 0 119 21 4 := by
  decide +kernel
