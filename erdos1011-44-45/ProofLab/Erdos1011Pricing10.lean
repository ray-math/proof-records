import ProofLab.Erdos1011Pricing10Batch0
import ProofLab.Erdos1011Pricing10Batch1
import ProofLab.Erdos1011Pricing10Batch2
import ProofLab.Erdos1011Pricing10Batch3
import ProofLab.Erdos1011Pricing10Batch4
import ProofLab.Erdos1011Pricing10Batch5
import ProofLab.Erdos1011Pricing10Batch6
import ProofLab.Erdos1011Pricing10Batch7
import ProofLab.Erdos1011Pricing10Batch8
import ProofLab.Erdos1011Pricing10Batch9
import ProofLab.Erdos1011Pricing10Batch10
import ProofLab.Erdos1011Pricing10Batch11
import ProofLab.Erdos1011Pricing10Batch12
import ProofLab.Erdos1011Pricing10Batch13
import ProofLab.Erdos1011Pricing10Batch14
import ProofLab.Erdos1011Pricing10Batch15
import ProofLab.Erdos1011Pricing10Batch16
import ProofLab.Erdos1011Pricing10Batch17
import ProofLab.Erdos1011Pricing10Batch18
import ProofLab.Erdos1011Pricing10Batch19
import ProofLab.Erdos1011Pricing10Batch20
import ProofLab.Erdos1011Pricing10Batch21
import ProofLab.Erdos1011Pricing10Batch22
import ProofLab.Erdos1011Pricing10Batch23
import ProofLab.Erdos1011Pricing10Batch24
import ProofLab.Erdos1011Pricing10Batch25
import ProofLab.Erdos1011Pricing10Batch26
import ProofLab.Erdos1011Pricing10Batch27
import ProofLab.Erdos1011Pricing10Batch28
import ProofLab.Erdos1011Pricing10Batch29
import ProofLab.Erdos1011Pricing10Batch30
import ProofLab.Erdos1011Pricing10Batch31
import ProofLab.Erdos1011Pricing10Batch32
import ProofLab.Erdos1011Pricing10Batch33
import ProofLab.Erdos1011Pricing10Batch34
import ProofLab.Erdos1011Pricing10Batch35
import ProofLab.Erdos1011Pricing10Batch36
import ProofLab.Erdos1011Pricing10Batch37
import ProofLab.Erdos1011Pricing10Batch38
import ProofLab.Erdos1011Pricing10Batch39

/- s=10, ℓ=5 universe 완전성 검사의 접합부. 정의와 가격표는
Erdos1011Pricing10Common, 배치 검사는 Batch0..39 참조.
나쁜 행이 아닌 행은 universe 행 값이 126 미만이고, 나쁜 행은
목록 `erdos1011Bad10`에 있다. -/

theorem erdos1011_univ10_complete {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011Univ10) (hjr : j &&& r = j) :
    erdos1011IsBad10 r j = true ∨
      erdos1011Row erdos1011Univ10 r j
        (erdos1011Price10 r j).1 (erdos1011Price10 r j).2 < 126 := by
  by_cases h1 : r < 759
  ·
    by_cases h2 : r < 487
    ·
      by_cases h3 : r < 339
      ·
        by_cases h4 : r < 218
        ·
          by_cases h5 : r < 133
          ·
            by_cases h6 : r < 83
            ·
              by_cases h7 : r < 53
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_0 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_53 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 106
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_83 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 119
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_106 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_119 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 177
            ·
              by_cases h7 : r < 159
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_133 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_159 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 189
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_177 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 205
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_189 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_205 (by omega) hr hj hjr
        ·
          by_cases h5 : r < 254
          ·
            by_cases h6 : r < 237
            ·
              by_cases h7 : r < 229
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_218 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_229 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 243
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_237 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 249
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_243 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_249 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 297
            ·
              by_cases h7 : r < 272
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_254 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_272 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 311
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_297 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 323
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_311 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_323 (by omega) hr hj hjr
      ·
        by_cases h4 : r < 429
        ·
          by_cases h5 : r < 379
          ·
            by_cases h6 : r < 360
            ·
              by_cases h7 : r < 350
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_339 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_350 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 367
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_360 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 374
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_367 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_374 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 397
            ·
              by_cases h7 : r < 383
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_379 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_383 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 410
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_397 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 421
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_410 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_421 (by omega) hr hj hjr
        ·
          by_cases h5 : r < 462
          ·
            by_cases h6 : r < 441
            ·
              by_cases h7 : r < 435
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_429 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_435 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 446
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_441 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 454
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_446 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_454 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 474
            ·
              by_cases h7 : r < 469
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_462 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_469 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 478
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_474 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 483
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_478 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_483 (by omega) hr hj hjr
    ·
      by_cases h3 : r < 638
      ·
        by_cases h4 : r < 526
        ·
          by_cases h5 : r < 503
          ·
            by_cases h6 : r < 494
            ·
              by_cases h7 : r < 491
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_487 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_491 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 497
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_494 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 501
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_497 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_501 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 508
            ·
              by_cases h7 : r < 506
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_503 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_506 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 510
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_508 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 511
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_510 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_511 (by omega) hr hj hjr
        ·
          by_cases h5 : r < 603
          ·
            by_cases h6 : r < 566
            ·
              by_cases h7 : r < 551
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_526 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_551 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 575
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_566 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 591
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_575 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_591 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 621
            ·
              by_cases h7 : r < 613
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_603 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_613 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 627
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_621 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 633
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_627 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_633 (by omega) hr hj hjr
      ·
        by_cases h4 : r < 721
        ·
          by_cases h5 : r < 689
          ·
            by_cases h6 : r < 663
            ·
              by_cases h7 : r < 650
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_638 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_650 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 673
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_663 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 683
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_673 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_683 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 700
            ·
              by_cases h7 : r < 695
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_689 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_695 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 704
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_700 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 715
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_704 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_715 (by omega) hr hj hjr
        ·
          by_cases h5 : r < 746
          ·
            by_cases h6 : r < 732
            ·
              by_cases h7 : r < 727
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_721 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_727 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 736
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_732 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 742
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_736 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_742 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 751
            ·
              by_cases h7 : r < 749
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_746 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_749 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 754
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_751 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 757
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_754 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_757 (by omega) hr hj hjr
  ·
    by_cases h2 : r < 951
    ·
      by_cases h3 : r < 876
      ·
        by_cases h4 : r < 822
        ·
          by_cases h5 : r < 776
          ·
            by_cases h6 : r < 764
            ·
              by_cases h7 : r < 762
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_759 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_762 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 766
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_764 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 767
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_766 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_767 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 799
            ·
              by_cases h7 : r < 790
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_776 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_790 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 809
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_799 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 815
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_809 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_815 (by omega) hr hj hjr
        ·
          by_cases h5 : r < 854
          ·
            by_cases h6 : r < 831
            ·
              by_cases h7 : r < 827
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_822 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_827 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 840
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_831 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 847
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_840 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_847 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 863
            ·
              by_cases h7 : r < 859
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_854 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_859 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 869
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_863 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 873
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_869 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_873 (by omega) hr hj hjr
      ·
        by_cases h4 : r < 909
        ·
          by_cases h5 : r < 890
          ·
            by_cases h6 : r < 882
            ·
              by_cases h7 : r < 879
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_876 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_879 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 885
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_882 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 887
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_885 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_887 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 894
            ·
              by_cases h7 : r < 892
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_890 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_892 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 895
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_894 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 901
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_895 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_901 (by omega) hr hj hjr
        ·
          by_cases h5 : r < 935
          ·
            by_cases h6 : r < 921
            ·
              by_cases h7 : r < 915
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_909 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_915 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 926
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_921 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 931
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_926 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_931 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 942
            ·
              by_cases h7 : r < 939
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_935 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_939 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 945
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_942 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 949
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_945 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_949 (by omega) hr hj hjr
    ·
      by_cases h3 : r < 1002
      ·
        by_cases h4 : r < 981
        ·
          by_cases h5 : r < 963
          ·
            by_cases h6 : r < 956
            ·
              by_cases h7 : r < 954
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_951 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_954 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 958
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_956 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 959
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_958 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_959 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 971
            ·
              by_cases h7 : r < 967
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_963 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_967 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 974
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_971 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 977
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_974 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_977 (by omega) hr hj hjr
        ·
          by_cases h5 : r < 991
          ·
            by_cases h6 : r < 986
            ·
              by_cases h7 : r < 983
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_981 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_983 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 988
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_986 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 990
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_988 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_990 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 996
            ·
              by_cases h7 : r < 993
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_991 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_993 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 998
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_996 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 1000
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_998 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1000 (by omega) hr hj hjr
      ·
        by_cases h4 : r < 1013
        ·
          by_cases h5 : r < 1007
          ·
            by_cases h6 : r < 1004
            ·
              by_cases h7 : r < 1003
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1002 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1003 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 1005
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1004 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 1006
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1005 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1006 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 1010
            ·
              by_cases h7 : r < 1008
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1007 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1008 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 1011
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1010 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 1012
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1011 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1012 (by omega) hr hj hjr
        ·
          by_cases h5 : r < 1019
          ·
            by_cases h6 : r < 1015
            ·
              by_cases h7 : r < 1014
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1013 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1014 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 1016
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1015 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 1018
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1016 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1018 (by omega) hr hj hjr
          ·
            by_cases h6 : r < 1021
            ·
              by_cases h7 : r < 1020
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1019 (by omega) hr hj hjr
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1020 (by omega) hr hj hjr
            ·
              by_cases h7 : r < 1022
              ·
                exact erdos1011_complete10_of_check erdos1011_univ10_complete_1021 (by omega) hr hj hjr
              ·
                by_cases h8 : r < 1023
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1022 (by omega) hr hj hjr
                ·
                  exact erdos1011_complete10_of_check erdos1011_univ10_complete_1023 (by omega) hr hj hjr
