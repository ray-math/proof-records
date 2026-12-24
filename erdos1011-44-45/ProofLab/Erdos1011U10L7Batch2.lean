import ProofLab.Erdos1011U10L7Common
import ProofLab.Erdos1011CheckRangeSplit

/- s=10, ℓ=7 universe 완전성 배치 3/6
(r 구간 509..722). -/
/- 구간 분할 (2026-12-21): 원래 한 번의 decide +kernel이 OOM이라 23씩 10조각으로 나눠 검사하고 합친다. 정리 이름·명제는 원래 그대로. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_0 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      509 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_1 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      532 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_2 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      555 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_3 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      578 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_4 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      601 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_5 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      624 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_6 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      647 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_7 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      670 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_8 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      693 23 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509_part_9 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      716 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem erdos1011_univU10L7_complete_509 :
    erdos1011CheckUnivRange erdos1011UnivU10L7 erdos1011CodesU10L7
      erdos1011PricesU10L7 10 59 erdos1011ClassesU10L7
      erdos1011BadU10L7
     
      509 214 = true :=
  (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_0 (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_1 (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_2 (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_3 (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_4 (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_5 (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_6 (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_7 (erdos1011_checkUnivRange_append erdos1011_univU10L7_complete_509_part_8 erdos1011_univU10L7_complete_509_part_9)))))))))
