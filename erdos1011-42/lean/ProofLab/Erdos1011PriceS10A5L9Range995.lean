import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range995Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range995Table : List Erdos1011PriceWitness := [
  ⟨995, 1, 4, 4, 38⟩,
  ⟨995, 2, 4, 4, 38⟩,
  ⟨995, 32, 4, 4, 38⟩,
  ⟨995, 33, 4, 6, 60⟩,
  ⟨995, 34, 4, 4, 60⟩,
  ⟨995, 64, 4, 4, 38⟩,
  ⟨995, 65, 4, 6, 60⟩,
  ⟨995, 66, 4, 6, 60⟩,
  ⟨995, 128, 4, 4, 38⟩,
  ⟨995, 129, 4, 6, 60⟩,
  ⟨995, 130, 4, 6, 60⟩,
  ⟨995, 160, 4, 6, 60⟩,
  ⟨995, 161, 4, 6, 78⟩,
  ⟨995, 162, 4, 6, 76⟩,
  ⟨995, 256, 4, 4, 38⟩,
  ⟨995, 258, 4, 6, 60⟩,
  ⟨995, 288, 4, 6, 60⟩,
  ⟨995, 290, 4, 6, 76⟩,
  ⟨995, 320, 4, 6, 60⟩,
  ⟨995, 322, 4, 6, 78⟩,
  ⟨995, 512, 4, 4, 38⟩,
  ⟨995, 513, 4, 6, 60⟩,
  ⟨995, 514, 4, 6, 60⟩,
  ⟨995, 544, 4, 6, 60⟩,
  ⟨995, 545, 4, 6, 78⟩,
  ⟨995, 546, 4, 6, 76⟩,
  ⟨995, 576, 4, 6, 60⟩,
  ⟨995, 577, 3, 8, 78⟩,
  ⟨995, 578, 4, 6, 78⟩,
  ⟨995, 640, 4, 6, 60⟩,
  ⟨995, 641, 4, 8, 78⟩,
  ⟨995, 642, 4, 6, 78⟩,
  ⟨995, 672, 4, 6, 78⟩,
  ⟨995, 673, 3, 8, 90⟩,
  ⟨995, 674, 4, 8, 88⟩,
  ⟨995, 768, 4, 6, 60⟩,
  ⟨995, 770, 4, 6, 78⟩,
  ⟨995, 800, 4, 6, 78⟩,
  ⟨995, 802, 4, 8, 88⟩,
  ⟨995, 832, 4, 8, 78⟩,
  ⟨995, 834, 3, 8, 90⟩,
  ⟨996, 4, 6, 4, 36⟩,
  ⟨996, 32, 6, 6, 36⟩,
  ⟨996, 36, 6, 6, 60⟩,
  ⟨996, 64, 6, 6, 36⟩,
  ⟨996, 68, 6, 6, 62⟩,
  ⟨996, 128, 6, 6, 36⟩,
  ⟨996, 132, 6, 6, 62⟩,
  ⟨996, 160, 6, 6, 64⟩,
  ⟨996, 164, 6, 8, 78⟩,
  ⟨996, 256, 6, 6, 36⟩,
  ⟨996, 260, 6, 6, 60⟩,
  ⟨996, 288, 6, 6, 62⟩,
  ⟨996, 292, 6, 6, 74⟩,
  ⟨996, 320, 6, 6, 64⟩,
  ⟨996, 324, 6, 8, 78⟩,
  ⟨996, 512, 6, 6, 36⟩,
  ⟨996, 516, 6, 6, 62⟩,
  ⟨996, 544, 6, 6, 64⟩,
  ⟨996, 548, 6, 8, 78⟩,
  ⟨996, 576, 6, 8, 64⟩,
  ⟨996, 580, 4, 8, 78⟩,
  ⟨996, 640, 6, 8, 64⟩,
  ⟨996, 644, 4, 8, 78⟩,
  ⟨996, 672, 4, 8, 78⟩,
  ⟨996, 676, 4, 8, 84⟩,
  ⟨996, 768, 6, 6, 64⟩,
  ⟨996, 772, 6, 8, 78⟩,
  ⟨996, 800, 4, 8, 80⟩,
  ⟨996, 804, 4, 8, 82⟩,
  ⟨996, 832, 4, 8, 78⟩,
  ⟨996, 836, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range995Keys : erdos1011PriceS10A5L9Range995Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range995Domain 995 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range995Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range995Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range995 {R J : Nat}
    (hR : 995 ≤ R ∧ R < 997) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range995Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range995Keys erdos1011PriceS10A5L9Range995Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range995
