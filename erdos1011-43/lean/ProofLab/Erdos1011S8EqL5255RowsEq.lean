import ProofLab.Erdos1011S8EqL5255RowsChunk0
import ProofLab.Erdos1011S8EqL5255RowsChunk1
import ProofLab.Erdos1011S8EqL5255RowsChunk2
import ProofLab.Erdos1011S8EqL5255RowsChunk3
import ProofLab.Erdos1011S8EqL5255RowsChunk4
import ProofLab.Erdos1011S8EqL5255RowsChunk5
import ProofLab.Erdos1011S8EqL5255RowsChunk6
import ProofLab.Erdos1011S8EqL5255RowsChunk7
import ProofLab.Erdos1011S8EqL5255RowsChunk8
import ProofLab.Erdos1011S8EqL5255RowsChunk9
import ProofLab.Erdos1011S8EqL5255RowsChunk10

/- 자동 생성 (s8eq_leaf_emit.py): l5_255 리터럴 행이 Lean 행 생성식과 같음 (타입당 decide 1회). -/

def erdos1011S8EqL5255Rows : List Erdos1011Row := erdos1011S8EqL5255RowsChunk0 ++ erdos1011S8EqL5255RowsChunk1 ++ erdos1011S8EqL5255RowsChunk2 ++ erdos1011S8EqL5255RowsChunk3 ++ erdos1011S8EqL5255RowsChunk4 ++ erdos1011S8EqL5255RowsChunk5 ++ erdos1011S8EqL5255RowsChunk6 ++ erdos1011S8EqL5255RowsChunk7 ++ erdos1011S8EqL5255RowsChunk8 ++ erdos1011S8EqL5255RowsChunk9 ++ erdos1011S8EqL5255RowsChunk10

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255Rows_eq :
    erdos1011S8EqL5255Rows = erdos1011S8EqRows 5 5 40 13 255 101 1 30 2 := by
  decide +kernel
