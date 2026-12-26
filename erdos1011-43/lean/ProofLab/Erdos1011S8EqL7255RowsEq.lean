import ProofLab.Erdos1011S8EqL7255RowsChunk0
import ProofLab.Erdos1011S8EqL7255RowsChunk1
import ProofLab.Erdos1011S8EqL7255RowsChunk2
import ProofLab.Erdos1011S8EqL7255RowsChunk3
import ProofLab.Erdos1011S8EqL7255RowsChunk4
import ProofLab.Erdos1011S8EqL7255RowsChunk5
import ProofLab.Erdos1011S8EqL7255RowsChunk6

/- 자동 생성 (s8eq_leaf_emit.py): l7_255 리터럴 행이 Lean 행 생성식과 같음 (타입당 decide 1회). -/

def erdos1011S8EqL7255Rows : List Erdos1011Row := erdos1011S8EqL7255RowsChunk0 ++ erdos1011S8EqL7255RowsChunk1 ++ erdos1011S8EqL7255RowsChunk2 ++ erdos1011S8EqL7255RowsChunk3 ++ erdos1011S8EqL7255RowsChunk4 ++ erdos1011S8EqL7255RowsChunk5 ++ erdos1011S8EqL7255RowsChunk6

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255Rows_eq :
    erdos1011S8EqL7255Rows = erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 := by
  decide +kernel
