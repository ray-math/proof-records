import ProofLab.Erdos1011S8EqL7247RowsChunk0
import ProofLab.Erdos1011S8EqL7247RowsChunk1
import ProofLab.Erdos1011S8EqL7247RowsChunk2
import ProofLab.Erdos1011S8EqL7247RowsChunk3
import ProofLab.Erdos1011S8EqL7247RowsChunk4
import ProofLab.Erdos1011S8EqL7247RowsChunk5
import ProofLab.Erdos1011S8EqL7247RowsChunk6
import ProofLab.Erdos1011S8EqL7247RowsChunk7

/- 자동 생성 (s8eq_leaf_emit.py): l7_247 리터럴 행이 Lean 행 생성식과 같음 (타입당 decide 1회). -/

def erdos1011S8EqL7247Rows : List Erdos1011Row := erdos1011S8EqL7247RowsChunk0 ++ erdos1011S8EqL7247RowsChunk1 ++ erdos1011S8EqL7247RowsChunk2 ++ erdos1011S8EqL7247RowsChunk3 ++ erdos1011S8EqL7247RowsChunk4 ++ erdos1011S8EqL7247RowsChunk5 ++ erdos1011S8EqL7247RowsChunk6 ++ erdos1011S8EqL7247RowsChunk7

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247Rows_eq :
    erdos1011S8EqL7247Rows = erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 := by
  decide +kernel
