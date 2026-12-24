import ProofLab.Erdos1011Pricing9Batch0
import ProofLab.Erdos1011Pricing9Batch1
import ProofLab.Erdos1011Pricing9Batch2
import ProofLab.Erdos1011Pricing9Batch3
import ProofLab.Erdos1011Pricing9Batch4
import ProofLab.Erdos1011Pricing9Batch5
import ProofLab.Erdos1011Pricing9Batch6
import ProofLab.Erdos1011Pricing9Batch7

/- s=9, ℓ=5 universe 가격 검사의 접합부. 정의와 가격표는
Erdos1011Pricing9Common, 배치 검사는 Batch0..7 참조. -/

theorem erdos1011_complete9_of_check {lo r j : Nat}
    (h : erdos1011CheckBadCompleteRange erdos1011Univ9 erdos1011Prices9 48
      [] lo 8 = true)
    (hr : lo ≤ r ∧ r < lo + 8) (hj : j ∈ erdos1011Univ9)
    (hjr : j &&& r = j) :
    erdos1011Row erdos1011Univ9 r j
      (erdos1011Prices9 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (erdos1011Prices9 (erdos1011Weight16 r) (erdos1011Weight16 j)).2
      < 2 * (48 + 1) := by
  rcases erdos1011_complete_of_check h hr hj hjr with hmem | hrow
  · cases hmem
  · exact hrow

theorem erdos1011_univ9_row_lt {r j : Nat} (hr : r < 512)
    (hj : j ∈ erdos1011Univ9) (hjr : j &&& r = j) :
    erdos1011Row erdos1011Univ9 r j
      (erdos1011Prices9 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (erdos1011Prices9 (erdos1011Weight16 r) (erdos1011Weight16 j)).2
      < 2 * (48 + 1) := by
  have hcases : (0 ≤ r ∧ r < 0+8) ∨
      (8 ≤ r ∧ r < 8+8) ∨
      (16 ≤ r ∧ r < 16+8) ∨
      (24 ≤ r ∧ r < 24+8) ∨
      (32 ≤ r ∧ r < 32+8) ∨
      (40 ≤ r ∧ r < 40+8) ∨
      (48 ≤ r ∧ r < 48+8) ∨
      (56 ≤ r ∧ r < 56+8) ∨
      (64 ≤ r ∧ r < 64+8) ∨
      (72 ≤ r ∧ r < 72+8) ∨
      (80 ≤ r ∧ r < 80+8) ∨
      (88 ≤ r ∧ r < 88+8) ∨
      (96 ≤ r ∧ r < 96+8) ∨
      (104 ≤ r ∧ r < 104+8) ∨
      (112 ≤ r ∧ r < 112+8) ∨
      (120 ≤ r ∧ r < 120+8) ∨
      (128 ≤ r ∧ r < 128+8) ∨
      (136 ≤ r ∧ r < 136+8) ∨
      (144 ≤ r ∧ r < 144+8) ∨
      (152 ≤ r ∧ r < 152+8) ∨
      (160 ≤ r ∧ r < 160+8) ∨
      (168 ≤ r ∧ r < 168+8) ∨
      (176 ≤ r ∧ r < 176+8) ∨
      (184 ≤ r ∧ r < 184+8) ∨
      (192 ≤ r ∧ r < 192+8) ∨
      (200 ≤ r ∧ r < 200+8) ∨
      (208 ≤ r ∧ r < 208+8) ∨
      (216 ≤ r ∧ r < 216+8) ∨
      (224 ≤ r ∧ r < 224+8) ∨
      (232 ≤ r ∧ r < 232+8) ∨
      (240 ≤ r ∧ r < 240+8) ∨
      (248 ≤ r ∧ r < 248+8) ∨
      (256 ≤ r ∧ r < 256+8) ∨
      (264 ≤ r ∧ r < 264+8) ∨
      (272 ≤ r ∧ r < 272+8) ∨
      (280 ≤ r ∧ r < 280+8) ∨
      (288 ≤ r ∧ r < 288+8) ∨
      (296 ≤ r ∧ r < 296+8) ∨
      (304 ≤ r ∧ r < 304+8) ∨
      (312 ≤ r ∧ r < 312+8) ∨
      (320 ≤ r ∧ r < 320+8) ∨
      (328 ≤ r ∧ r < 328+8) ∨
      (336 ≤ r ∧ r < 336+8) ∨
      (344 ≤ r ∧ r < 344+8) ∨
      (352 ≤ r ∧ r < 352+8) ∨
      (360 ≤ r ∧ r < 360+8) ∨
      (368 ≤ r ∧ r < 368+8) ∨
      (376 ≤ r ∧ r < 376+8) ∨
      (384 ≤ r ∧ r < 384+8) ∨
      (392 ≤ r ∧ r < 392+8) ∨
      (400 ≤ r ∧ r < 400+8) ∨
      (408 ≤ r ∧ r < 408+8) ∨
      (416 ≤ r ∧ r < 416+8) ∨
      (424 ≤ r ∧ r < 424+8) ∨
      (432 ≤ r ∧ r < 432+8) ∨
      (440 ≤ r ∧ r < 440+8) ∨
      (448 ≤ r ∧ r < 448+8) ∨
      (456 ≤ r ∧ r < 456+8) ∨
      (464 ≤ r ∧ r < 464+8) ∨
      (472 ≤ r ∧ r < 472+8) ∨
      (480 ≤ r ∧ r < 480+8) ∨
      (488 ≤ r ∧ r < 488+8) ∨
      (496 ≤ r ∧ r < 496+8) ∨
      (504 ≤ r ∧ r < 504+8) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_0 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_8 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_16 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_24 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_32 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_40 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_48 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_56 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_64 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_72 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_80 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_88 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_96 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_104 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_112 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_120 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_128 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_136 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_144 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_152 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_160 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_168 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_176 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_184 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_192 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_200 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_208 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_216 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_224 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_232 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_240 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_248 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_256 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_264 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_272 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_280 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_288 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_296 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_304 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_312 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_320 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_328 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_336 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_344 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_352 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_360 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_368 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_376 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_384 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_392 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_400 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_408 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_416 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_424 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_432 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_440 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_448 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_456 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_464 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_472 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_480 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_488 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_496 h hj hjr
  · exact erdos1011_complete9_of_check erdos1011_univ9_complete_504 h hj hjr

/-- s=9, ℓ=5: universe의 부분목록인 모든 모델 족에서 q=48
가격 존재. 모델 열거가 필요 없다. -/
theorem erdos1011_exists_price9_of_sublist {u : List Nat} {r j : Nat}
    (hsub : List.Sublist u erdos1011Univ9) (hr : r < 512)
    (hj : j ∈ u) (hjr : j &&& r = j) :
    ∃ a b, erdos1011Row u r j a b < 2 * (48 + 1) := by
  refine ⟨(erdos1011Prices9 (erdos1011Weight16 r) (erdos1011Weight16 j)).1,
    (erdos1011Prices9 (erdos1011Weight16 r) (erdos1011Weight16 j)).2, ?_⟩
  have huniv := erdos1011_univ9_row_lt hr (List.Sublist.mem hj hsub) hjr
  have hle := erdos1011_row_le_of_sublist hsub r j
    (erdos1011Prices9 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
    (erdos1011Prices9 (erdos1011Weight16 r) (erdos1011Weight16 j)).2
  omega
