import ProofLab.Erdos1011U10L5Ext6HitBatch11Part0
import ProofLab.Erdos1011U10L5Ext6HitBatch11Part1
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=5 hit 마스크 배치 12/21
(마스크 구간 561..611). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext6_mask_561 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext6 10 56
      erdos1011ExtPairsU10L5Ext6 6
      561 51 = true :=
  (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext6_mask_561_part_0 erdos1011_hitU10L5Ext6_mask_561_part_1)
