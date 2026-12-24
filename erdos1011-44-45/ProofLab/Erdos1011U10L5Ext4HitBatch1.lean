import ProofLab.Erdos1011U10L5Ext4HitBatch1Part0
import ProofLab.Erdos1011U10L5Ext4HitBatch1Part1
import ProofLab.Erdos1011U10L5Ext4HitBatch1Part2
import ProofLab.Erdos1011U10L5Ext4HitBatch1Part3
import ProofLab.Erdos1011U10L5Ext4HitBatch1Part4
import ProofLab.Erdos1011U10L5Ext4HitBatch1Part5
import ProofLab.Erdos1011U10L5Ext4HitBatch1Part6
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=5 hit 마스크 배치 2/5
(마스크 구간 216..431). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext4_mask_216 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext4 10 58
      erdos1011ExtPairsU10L5Ext4 4
     
      216 216 = true :=
  (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_216_part_0 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_216_part_1 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_216_part_2 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_216_part_3 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_216_part_4 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_216_part_5 erdos1011_hitU10L5Ext4_mask_216_part_6))))))
