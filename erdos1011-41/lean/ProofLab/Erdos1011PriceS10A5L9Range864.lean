import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range864Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range864Table : List Erdos1011PriceWitness := [
  ⟨864, 32, 8, 8, 34⟩,
  ⟨864, 64, 8, 6, 34⟩,
  ⟨864, 256, 8, 6, 32⟩,
  ⟨864, 288, 8, 8, 50⟩,
  ⟨864, 320, 8, 8, 50⟩,
  ⟨864, 512, 8, 8, 34⟩,
  ⟨864, 544, 6, 10, 46⟩,
  ⟨864, 576, 6, 8, 50⟩,
  ⟨864, 768, 6, 8, 50⟩,
  ⟨864, 800, 6, 10, 50⟩,
  ⟨864, 832, 6, 10, 54⟩,
  ⟨865, 1, 6, 6, 40⟩,
  ⟨865, 32, 6, 6, 40⟩,
  ⟨865, 33, 6, 8, 58⟩,
  ⟨865, 64, 8, 6, 38⟩,
  ⟨865, 65, 6, 6, 60⟩,
  ⟨865, 256, 8, 6, 38⟩,
  ⟨865, 288, 6, 6, 60⟩,
  ⟨865, 320, 6, 8, 62⟩,
  ⟨865, 512, 6, 8, 36⟩,
  ⟨865, 513, 6, 8, 56⟩,
  ⟨865, 544, 6, 8, 56⟩,
  ⟨865, 545, 4, 10, 66⟩,
  ⟨865, 576, 6, 8, 56⟩,
  ⟨865, 577, 6, 8, 66⟩,
  ⟨865, 768, 6, 8, 56⟩,
  ⟨865, 800, 6, 8, 66⟩,
  ⟨865, 832, 6, 8, 70⟩,
  ⟨866, 2, 8, 6, 40⟩,
  ⟨866, 32, 8, 8, 42⟩,
  ⟨866, 34, 8, 8, 66⟩,
  ⟨866, 64, 8, 6, 42⟩,
  ⟨866, 66, 8, 6, 64⟩,
  ⟨866, 256, 8, 4, 40⟩,
  ⟨866, 258, 8, 6, 62⟩,
  ⟨866, 288, 8, 6, 66⟩,
  ⟨866, 290, 8, 8, 74⟩,
  ⟨866, 320, 8, 6, 66⟩,
  ⟨866, 322, 8, 8, 74⟩,
  ⟨866, 512, 6, 8, 40⟩,
  ⟨866, 514, 6, 8, 60⟩,
  ⟨866, 544, 6, 10, 58⟩,
  ⟨866, 546, 4, 10, 68⟩,
  ⟨866, 576, 6, 8, 60⟩,
  ⟨866, 578, 6, 8, 68⟩,
  ⟨866, 768, 6, 8, 60⟩,
  ⟨866, 770, 6, 8, 68⟩,
  ⟨866, 800, 6, 8, 68⟩,
  ⟨866, 802, 6, 10, 66⟩,
  ⟨866, 832, 6, 8, 70⟩,
  ⟨866, 834, 6, 10, 68⟩,
  ⟨867, 1, 6, 6, 40⟩,
  ⟨867, 2, 6, 6, 40⟩,
  ⟨867, 32, 6, 6, 40⟩,
  ⟨867, 33, 6, 8, 66⟩,
  ⟨867, 34, 6, 6, 66⟩,
  ⟨867, 64, 6, 4, 40⟩,
  ⟨867, 65, 6, 6, 66⟩,
  ⟨867, 66, 6, 6, 64⟩,
  ⟨867, 256, 6, 4, 40⟩,
  ⟨867, 258, 6, 6, 64⟩,
  ⟨867, 288, 6, 6, 64⟩,
  ⟨867, 290, 6, 6, 80⟩,
  ⟨867, 320, 6, 6, 66⟩,
  ⟨867, 322, 6, 6, 82⟩,
  ⟨867, 512, 6, 6, 40⟩,
  ⟨867, 513, 4, 8, 62⟩,
  ⟨867, 514, 6, 8, 66⟩,
  ⟨867, 544, 6, 8, 66⟩,
  ⟨867, 545, 4, 8, 74⟩,
  ⟨867, 546, 4, 8, 78⟩,
  ⟨867, 576, 6, 6, 66⟩,
  ⟨867, 577, 4, 8, 74⟩,
  ⟨867, 578, 4, 8, 78⟩,
  ⟨867, 768, 6, 6, 66⟩,
  ⟨867, 770, 4, 8, 78⟩,
  ⟨867, 800, 4, 8, 78⟩,
  ⟨867, 802, 4, 8, 82⟩,
  ⟨867, 832, 4, 8, 82⟩,
  ⟨867, 834, 4, 8, 86⟩]

theorem erdos1011PriceS10A5L9Range864Keys : erdos1011PriceS10A5L9Range864Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range864Domain 864 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range864Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range864Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range864 {R J : Nat}
    (hR : 864 ≤ R ∧ R < 868) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range864Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range864Keys erdos1011PriceS10A5L9Range864Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range864
