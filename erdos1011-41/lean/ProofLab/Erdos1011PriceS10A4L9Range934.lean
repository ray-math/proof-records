import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range934Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range934Table : List Erdos1011PriceWitness := [
  ⟨934, 2, 6, 6, 42⟩,
  ⟨934, 4, 6, 6, 42⟩,
  ⟨934, 32, 6, 4, 42⟩,
  ⟨934, 34, 6, 6, 66⟩,
  ⟨934, 36, 6, 6, 66⟩,
  ⟨934, 128, 6, 6, 42⟩,
  ⟨934, 130, 6, 6, 66⟩,
  ⟨934, 132, 6, 6, 68⟩,
  ⟨934, 160, 6, 6, 68⟩,
  ⟨934, 162, 6, 6, 82⟩,
  ⟨934, 164, 6, 8, 82⟩,
  ⟨934, 256, 6, 6, 42⟩,
  ⟨934, 258, 6, 6, 70⟩,
  ⟨934, 260, 6, 6, 68⟩,
  ⟨934, 288, 6, 6, 66⟩,
  ⟨934, 290, 6, 6, 84⟩,
  ⟨934, 292, 6, 6, 80⟩,
  ⟨934, 512, 6, 8, 40⟩,
  ⟨934, 514, 6, 8, 66⟩,
  ⟨934, 516, 4, 8, 62⟩,
  ⟨934, 544, 6, 8, 66⟩,
  ⟨934, 546, 4, 8, 78⟩,
  ⟨934, 548, 4, 8, 72⟩,
  ⟨934, 640, 6, 8, 66⟩,
  ⟨934, 642, 4, 8, 76⟩,
  ⟨934, 644, 4, 8, 70⟩,
  ⟨934, 672, 4, 8, 78⟩,
  ⟨934, 674, 4, 8, 78⟩,
  ⟨934, 676, 4, 8, 72⟩,
  ⟨934, 768, 6, 8, 66⟩,
  ⟨934, 770, 4, 8, 76⟩,
  ⟨934, 772, 4, 8, 70⟩,
  ⟨934, 800, 4, 8, 78⟩,
  ⟨934, 802, 4, 8, 78⟩,
  ⟨934, 804, 4, 8, 72⟩]

theorem erdos1011PriceS10A4L9Range934Keys : erdos1011PriceS10A4L9Range934Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range934Domain 934 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range934Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range934Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range934 {R J : Nat}
    (hR : 934 ≤ R ∧ R < 935) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range934Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range934Keys erdos1011PriceS10A4L9Range934Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range934
