import ProofLab.Erdos1011LPV2S9A4L7Probe1R119J21T2RowsChunk0
import ProofLab.Erdos1011LPV2S9A4L7Probe1R119J21T2RowsChunk1
import ProofLab.Erdos1011LPV2S9A4L7Probe1R119J21T2RowsChunk2
import ProofLab.Erdos1011LPV2S9A4L7Probe1R119J21T2RowsChunk3
import ProofLab.Erdos1011LPV2S9A4L7Probe1R119J21T2RowsChunk4
import ProofLab.Erdos1011LPV2S9A4L7Probe1R119J21T2RowsChunk5
import ProofLab.Erdos1011LPV2S9A4L7Probe1R119J21T2RowsChunk6

/- One equality per representative type, to be checked by Lean. -/

def erdos1011LP_s9a4l7_R119J21t2_rows : List Erdos1011Row := erdos1011LP_s9a4l7_R119J21t2_rows_chunk0 ++ erdos1011LP_s9a4l7_R119J21t2_rows_chunk1 ++ erdos1011LP_s9a4l7_R119J21t2_rows_chunk2 ++ erdos1011LP_s9a4l7_R119J21t2_rows_chunk3 ++ erdos1011LP_s9a4l7_R119J21t2_rows_chunk4 ++ erdos1011LP_s9a4l7_R119J21t2_rows_chunk5 ++ erdos1011LP_s9a4l7_R119J21t2_rows_chunk6

set_option maxRecDepth 65536 in
theorem erdos1011LP_s9a4l7_R119J21t2_rows_eq :
    erdos1011LP_s9a4l7_R119J21t2_rows = erdos1011LPRows 9 7 4 57 17 0 119 21 2 := by
  decide +kernel
