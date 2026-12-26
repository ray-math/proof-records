import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range929Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range929Table : List Erdos1011PriceWitness := [
  ⟨929, 1, 8, 6, 40⟩,
  ⟨929, 32, 8, 4, 38⟩,
  ⟨929, 33, 6, 6, 62⟩,
  ⟨929, 128, 8, 6, 38⟩,
  ⟨929, 129, 6, 6, 64⟩,
  ⟨929, 160, 8, 6, 62⟩,
  ⟨929, 161, 6, 8, 72⟩,
  ⟨929, 256, 6, 8, 40⟩,
  ⟨929, 288, 6, 8, 60⟩,
  ⟨929, 512, 6, 8, 40⟩,
  ⟨929, 513, 6, 8, 58⟩,
  ⟨929, 544, 6, 8, 60⟩,
  ⟨929, 545, 6, 8, 66⟩,
  ⟨929, 640, 6, 8, 60⟩,
  ⟨929, 641, 6, 8, 66⟩,
  ⟨929, 672, 6, 8, 68⟩,
  ⟨929, 673, 6, 8, 62⟩,
  ⟨929, 768, 6, 8, 54⟩,
  ⟨929, 800, 6, 8, 62⟩,
  ⟨930, 2, 8, 6, 38⟩,
  ⟨930, 32, 8, 6, 38⟩,
  ⟨930, 34, 8, 6, 60⟩,
  ⟨930, 128, 8, 6, 40⟩,
  ⟨930, 130, 6, 6, 62⟩,
  ⟨930, 160, 6, 8, 64⟩,
  ⟨930, 162, 6, 8, 72⟩,
  ⟨930, 256, 8, 6, 40⟩,
  ⟨930, 258, 6, 8, 64⟩,
  ⟨930, 288, 6, 6, 62⟩,
  ⟨930, 290, 6, 8, 72⟩,
  ⟨930, 512, 6, 8, 36⟩,
  ⟨930, 514, 6, 8, 56⟩,
  ⟨930, 544, 6, 8, 56⟩,
  ⟨930, 546, 6, 8, 64⟩,
  ⟨930, 640, 6, 8, 54⟩,
  ⟨930, 642, 6, 8, 62⟩,
  ⟨930, 672, 6, 8, 62⟩,
  ⟨930, 674, 6, 8, 58⟩,
  ⟨930, 768, 6, 8, 54⟩,
  ⟨930, 770, 6, 8, 62⟩,
  ⟨930, 800, 6, 8, 62⟩,
  ⟨930, 802, 6, 8, 58⟩,
  ⟨931, 1, 6, 6, 42⟩,
  ⟨931, 2, 6, 6, 42⟩,
  ⟨931, 32, 6, 4, 40⟩,
  ⟨931, 33, 6, 6, 66⟩,
  ⟨931, 34, 6, 6, 66⟩,
  ⟨931, 128, 6, 4, 42⟩,
  ⟨931, 129, 6, 6, 68⟩,
  ⟨931, 130, 6, 6, 66⟩,
  ⟨931, 160, 6, 6, 66⟩,
  ⟨931, 161, 6, 8, 82⟩,
  ⟨931, 162, 6, 6, 80⟩,
  ⟨931, 256, 6, 6, 42⟩,
  ⟨931, 258, 6, 8, 68⟩,
  ⟨931, 288, 6, 6, 66⟩,
  ⟨931, 290, 6, 8, 82⟩,
  ⟨931, 512, 6, 6, 42⟩,
  ⟨931, 513, 4, 8, 66⟩,
  ⟨931, 514, 6, 8, 68⟩,
  ⟨931, 544, 6, 6, 66⟩,
  ⟨931, 545, 4, 8, 78⟩,
  ⟨931, 546, 6, 8, 82⟩,
  ⟨931, 640, 6, 6, 68⟩,
  ⟨931, 641, 4, 8, 76⟩,
  ⟨931, 642, 6, 8, 82⟩,
  ⟨931, 672, 6, 8, 82⟩,
  ⟨931, 673, 4, 8, 80⟩,
  ⟨931, 674, 6, 8, 84⟩,
  ⟨931, 768, 4, 8, 66⟩,
  ⟨931, 770, 4, 8, 74⟩,
  ⟨931, 800, 4, 8, 78⟩,
  ⟨931, 802, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range929Keys : erdos1011PriceS10A4L9Range929Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range929Domain 929 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range929Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range929Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range929 {R J : Nat}
    (hR : 929 ≤ R ∧ R < 932) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range929Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range929Keys erdos1011PriceS10A4L9Range929Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range929
