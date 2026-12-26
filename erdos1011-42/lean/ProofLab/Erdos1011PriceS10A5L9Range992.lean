import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range992Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range992Table : List Erdos1011PriceWitness := [
  ⟨992, 32, 6, 6, 36⟩,
  ⟨992, 64, 6, 6, 36⟩,
  ⟨992, 128, 6, 6, 36⟩,
  ⟨992, 160, 6, 8, 56⟩,
  ⟨992, 256, 6, 6, 36⟩,
  ⟨992, 288, 6, 6, 56⟩,
  ⟨992, 320, 6, 8, 56⟩,
  ⟨992, 512, 6, 6, 36⟩,
  ⟨992, 544, 6, 8, 56⟩,
  ⟨992, 576, 6, 8, 56⟩,
  ⟨992, 640, 6, 8, 56⟩,
  ⟨992, 672, 6, 10, 68⟩,
  ⟨992, 768, 6, 8, 56⟩,
  ⟨992, 800, 6, 8, 66⟩,
  ⟨992, 832, 6, 10, 68⟩,
  ⟨993, 1, 6, 4, 36⟩,
  ⟨993, 32, 6, 4, 36⟩,
  ⟨993, 33, 6, 6, 60⟩,
  ⟨993, 64, 6, 6, 36⟩,
  ⟨993, 65, 6, 6, 62⟩,
  ⟨993, 128, 6, 6, 36⟩,
  ⟨993, 129, 6, 6, 62⟩,
  ⟨993, 160, 6, 6, 62⟩,
  ⟨993, 161, 4, 8, 78⟩,
  ⟨993, 256, 6, 6, 36⟩,
  ⟨993, 288, 6, 6, 62⟩,
  ⟨993, 320, 4, 8, 64⟩,
  ⟨993, 512, 6, 6, 36⟩,
  ⟨993, 513, 6, 6, 62⟩,
  ⟨993, 544, 6, 6, 62⟩,
  ⟨993, 545, 4, 8, 78⟩,
  ⟨993, 576, 4, 8, 64⟩,
  ⟨993, 577, 4, 8, 76⟩,
  ⟨993, 640, 4, 8, 64⟩,
  ⟨993, 641, 4, 8, 76⟩,
  ⟨993, 672, 4, 8, 76⟩,
  ⟨993, 673, 4, 8, 84⟩,
  ⟨993, 768, 4, 8, 64⟩,
  ⟨993, 800, 4, 8, 76⟩,
  ⟨993, 832, 4, 8, 76⟩,
  ⟨994, 2, 6, 4, 40⟩,
  ⟨994, 32, 6, 6, 42⟩,
  ⟨994, 34, 6, 6, 66⟩,
  ⟨994, 64, 6, 6, 42⟩,
  ⟨994, 66, 6, 6, 66⟩,
  ⟨994, 128, 6, 6, 42⟩,
  ⟨994, 130, 6, 6, 66⟩,
  ⟨994, 160, 6, 8, 68⟩,
  ⟨994, 162, 6, 8, 82⟩,
  ⟨994, 256, 6, 4, 42⟩,
  ⟨994, 258, 6, 6, 66⟩,
  ⟨994, 288, 6, 6, 66⟩,
  ⟨994, 290, 6, 6, 80⟩,
  ⟨994, 320, 6, 6, 68⟩,
  ⟨994, 322, 6, 8, 82⟩,
  ⟨994, 512, 6, 6, 42⟩,
  ⟨994, 514, 6, 6, 66⟩,
  ⟨994, 544, 6, 8, 68⟩,
  ⟨994, 546, 6, 8, 82⟩,
  ⟨994, 576, 4, 8, 68⟩,
  ⟨994, 578, 4, 8, 80⟩,
  ⟨994, 640, 4, 8, 68⟩,
  ⟨994, 642, 4, 8, 80⟩,
  ⟨994, 672, 4, 8, 80⟩,
  ⟨994, 674, 4, 8, 86⟩,
  ⟨994, 768, 6, 6, 68⟩,
  ⟨994, 770, 6, 8, 82⟩,
  ⟨994, 800, 6, 8, 82⟩,
  ⟨994, 802, 6, 8, 86⟩,
  ⟨994, 832, 4, 8, 80⟩,
  ⟨994, 834, 4, 8, 88⟩]

theorem erdos1011PriceS10A5L9Range992Keys : erdos1011PriceS10A5L9Range992Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range992Domain 992 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range992Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range992Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range992 {R J : Nat}
    (hR : 992 ≤ R ∧ R < 995) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range992Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range992Keys erdos1011PriceS10A5L9Range992Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range992
