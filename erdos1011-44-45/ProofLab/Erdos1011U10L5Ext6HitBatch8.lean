import ProofLab.Erdos1011U10L5Ext6HitBatch8Part0
import ProofLab.Erdos1011U10L5Ext6HitBatch8Part1
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=5 hit 마스크 배치 9/21
(마스크 구간 408..458). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext6_mask_408 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext6 10 56
      erdos1011ExtPairsU10L5Ext6 6
      408 51 = true :=
  (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext6_mask_408_part_0 erdos1011_hitU10L5Ext6_mask_408_part_1)
