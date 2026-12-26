import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T5RowsChunk0
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T5RowsChunk1
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T5RowsChunk2
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T5RowsChunk3
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T5RowsChunk4
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T5RowsChunk5

/- One equality per representative type, to be checked by Lean. -/

def erdos1011LP_s8l5_R47J37t5_rows : List Erdos1011Row := erdos1011LP_s8l5_R47J37t5_rows_chunk0 ++ erdos1011LP_s8l5_R47J37t5_rows_chunk1 ++ erdos1011LP_s8l5_R47J37t5_rows_chunk2 ++ erdos1011LP_s8l5_R47J37t5_rows_chunk3 ++ erdos1011LP_s8l5_R47J37t5_rows_chunk4 ++ erdos1011LP_s8l5_R47J37t5_rows_chunk5

set_option maxRecDepth 65536 in
theorem erdos1011LP_s8l5_R47J37t5_rows_eq :
    erdos1011LP_s8l5_R47J37t5_rows = erdos1011LPRows 8 5 5 40 13 0 47 37 5 := by
  decide +kernel
