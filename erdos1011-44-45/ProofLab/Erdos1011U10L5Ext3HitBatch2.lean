import ProofLab.Erdos1011U10L5Ext3HitBatch2Part0
import ProofLab.Erdos1011U10L5Ext3HitBatch2Part1
import ProofLab.Erdos1011U10L5Ext3HitBatch2Part2
import ProofLab.Erdos1011U10L5Ext3HitBatch2Part3
import ProofLab.Erdos1011U10L5Ext3HitBatch2Part4
import ProofLab.Erdos1011U10L5Ext3HitBatch2Part5
import ProofLab.Erdos1011U10L5Ext3HitBatch2Part6
import ProofLab.Erdos1011U10L5Ext3HitBatch2Part7
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=5 hit 마스크 배치 3/4
(마스크 구간 512..767). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext3_mask_512 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext3 10 59
      erdos1011ExtPairsU10L5Ext3 3
     
      512 256 = true :=
  (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext3_mask_512_part_0 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext3_mask_512_part_1 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext3_mask_512_part_2 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext3_mask_512_part_3 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext3_mask_512_part_4 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext3_mask_512_part_5 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext3_mask_512_part_6 erdos1011_hitU10L5Ext3_mask_512_part_7)))))))
