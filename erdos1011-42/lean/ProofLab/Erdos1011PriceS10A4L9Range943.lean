import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range943Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range943Table : List Erdos1011PriceWitness := [
  ⟨943, 1, 4, 4, 42⟩,
  ⟨943, 2, 4, 4, 42⟩,
  ⟨943, 4, 4, 4, 42⟩,
  ⟨943, 5, 4, 6, 68⟩,
  ⟨943, 8, 4, 2, 42⟩,
  ⟨943, 9, 4, 4, 68⟩,
  ⟨943, 10, 4, 4, 68⟩,
  ⟨943, 32, 4, 0, 40⟩,
  ⟨943, 33, 4, 4, 66⟩,
  ⟨943, 34, 4, 4, 66⟩,
  ⟨943, 36, 4, 4, 66⟩,
  ⟨943, 37, 4, 6, 86⟩,
  ⟨943, 40, 4, 2, 66⟩,
  ⟨943, 41, 4, 4, 86⟩,
  ⟨943, 42, 4, 4, 86⟩,
  ⟨943, 128, 4, 2, 42⟩,
  ⟨943, 129, 4, 4, 68⟩,
  ⟨943, 130, 4, 4, 68⟩,
  ⟨943, 132, 4, 4, 68⟩,
  ⟨943, 133, 4, 6, 88⟩,
  ⟨943, 136, 4, 4, 66⟩,
  ⟨943, 137, 4, 6, 86⟩,
  ⟨943, 138, 4, 6, 86⟩,
  ⟨943, 160, 4, 2, 66⟩,
  ⟨943, 161, 4, 4, 86⟩,
  ⟨943, 162, 4, 4, 86⟩,
  ⟨943, 164, 4, 4, 86⟩,
  ⟨943, 165, 3, 6, 100⟩,
  ⟨943, 168, 4, 4, 84⟩,
  ⟨943, 169, 4, 6, 98⟩,
  ⟨943, 170, 4, 6, 98⟩,
  ⟨943, 256, 4, 4, 42⟩,
  ⟨943, 258, 4, 6, 68⟩,
  ⟨943, 260, 4, 6, 68⟩,
  ⟨943, 264, 4, 4, 68⟩,
  ⟨943, 266, 4, 6, 88⟩,
  ⟨943, 288, 4, 4, 66⟩,
  ⟨943, 290, 4, 6, 86⟩,
  ⟨943, 292, 3, 6, 86⟩,
  ⟨943, 296, 4, 4, 86⟩,
  ⟨943, 298, 3, 6, 100⟩,
  ⟨943, 512, 4, 4, 42⟩,
  ⟨943, 513, 4, 6, 68⟩,
  ⟨943, 514, 4, 6, 68⟩,
  ⟨943, 516, 4, 6, 68⟩,
  ⟨943, 517, 3, 8, 83⟩,
  ⟨943, 520, 4, 4, 68⟩,
  ⟨943, 521, 3, 6, 87⟩,
  ⟨943, 522, 3, 6, 87⟩,
  ⟨943, 544, 4, 4, 66⟩,
  ⟨943, 545, 3, 6, 86⟩,
  ⟨943, 546, 3, 6, 86⟩,
  ⟨943, 548, 3, 6, 84⟩,
  ⟨943, 549, 3, 8, 94⟩,
  ⟨943, 552, 4, 4, 86⟩,
  ⟨943, 553, 3, 6, 98⟩,
  ⟨943, 554, 3, 6, 98⟩,
  ⟨943, 640, 4, 4, 68⟩,
  ⟨943, 641, 3, 6, 87⟩,
  ⟨943, 642, 3, 6, 87⟩,
  ⟨943, 644, 3, 6, 85⟩,
  ⟨943, 645, 3, 8, 93⟩,
  ⟨943, 648, 4, 6, 86⟩,
  ⟨943, 649, 3, 6, 99⟩,
  ⟨943, 650, 3, 6, 99⟩,
  ⟨943, 672, 4, 4, 86⟩,
  ⟨943, 673, 3, 6, 98⟩,
  ⟨943, 674, 3, 6, 98⟩,
  ⟨943, 676, 3, 6, 96⟩,
  ⟨943, 680, 4, 6, 98⟩,
  ⟨943, 768, 4, 6, 68⟩,
  ⟨943, 770, 3, 8, 83⟩,
  ⟨943, 772, 3, 8, 81⟩,
  ⟨943, 776, 3, 6, 85⟩,
  ⟨943, 778, 3, 8, 93⟩,
  ⟨943, 800, 3, 6, 84⟩,
  ⟨943, 802, 3, 8, 94⟩,
  ⟨943, 804, 2, 8, 92⟩,
  ⟨943, 808, 3, 6, 96⟩]

theorem erdos1011PriceS10A4L9Range943Keys : erdos1011PriceS10A4L9Range943Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range943Domain 943 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range943Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range943Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range943 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range943Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range943Keys erdos1011PriceS10A4L9Range943Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range943
