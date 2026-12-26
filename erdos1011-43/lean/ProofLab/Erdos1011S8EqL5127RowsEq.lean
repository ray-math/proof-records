import ProofLab.Erdos1011S8EqL5127RowsChunk0
import ProofLab.Erdos1011S8EqL5127RowsChunk1
import ProofLab.Erdos1011S8EqL5127RowsChunk2
import ProofLab.Erdos1011S8EqL5127RowsChunk3
import ProofLab.Erdos1011S8EqL5127RowsChunk4
import ProofLab.Erdos1011S8EqL5127RowsChunk5
import ProofLab.Erdos1011S8EqL5127RowsChunk6
import ProofLab.Erdos1011S8EqL5127RowsChunk7
import ProofLab.Erdos1011S8EqL5127RowsChunk8
import ProofLab.Erdos1011S8EqL5127RowsChunk9
import ProofLab.Erdos1011S8EqL5127RowsChunk10
import ProofLab.Erdos1011S8EqL5127RowsChunk11

/- 자동 생성 (s8eq_leaf_emit.py): l5_127 리터럴 행이 Lean 행 생성식과 같음 (타입당 decide 1회). -/

def erdos1011S8EqL5127Rows : List Erdos1011Row := erdos1011S8EqL5127RowsChunk0 ++ erdos1011S8EqL5127RowsChunk1 ++ erdos1011S8EqL5127RowsChunk2 ++ erdos1011S8EqL5127RowsChunk3 ++ erdos1011S8EqL5127RowsChunk4 ++ erdos1011S8EqL5127RowsChunk5 ++ erdos1011S8EqL5127RowsChunk6 ++ erdos1011S8EqL5127RowsChunk7 ++ erdos1011S8EqL5127RowsChunk8 ++ erdos1011S8EqL5127RowsChunk9 ++ erdos1011S8EqL5127RowsChunk10 ++ erdos1011S8EqL5127RowsChunk11

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5127Rows_eq :
    erdos1011S8EqL5127Rows = erdos1011S8EqRows 5 5 40 13 127 101 2 34 6 := by
  decide +kernel
