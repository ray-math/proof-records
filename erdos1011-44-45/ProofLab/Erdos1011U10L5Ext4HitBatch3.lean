import ProofLab.Erdos1011U10L5Ext4HitBatch3Part0
import ProofLab.Erdos1011U10L5Ext4HitBatch3Part1
import ProofLab.Erdos1011U10L5Ext4HitBatch3Part2
import ProofLab.Erdos1011U10L5Ext4HitBatch3Part3
import ProofLab.Erdos1011U10L5Ext4HitBatch3Part4
import ProofLab.Erdos1011U10L5Ext4HitBatch3Part5
import ProofLab.Erdos1011U10L5Ext4HitBatch3Part6
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=5 hit 마스크 배치 4/5
(마스크 구간 648..863). -/
/- 구간 분할 조립 (2026-12-21): 파트 파일들의 검사를 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hitU10L5Ext4_mask_648 :
    erdos1011CheckHitMaskRange erdos1011BadDataU10L5Ext4 10 58
      erdos1011ExtPairsU10L5Ext4 4
     
      648 216 = true :=
  (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_648_part_0 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_648_part_1 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_648_part_2 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_648_part_3 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_648_part_4 (erdos1011_checkHitMaskRange_append erdos1011_hitU10L5Ext4_mask_648_part_5 erdos1011_hitU10L5Ext4_mask_648_part_6))))))
