import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range964Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range964Table : List Erdos1011PriceWitness := [
  ⟨964, 4, 8, 6, 38⟩,
  ⟨964, 64, 8, 6, 38⟩,
  ⟨964, 68, 6, 6, 60⟩,
  ⟨964, 128, 6, 8, 38⟩,
  ⟨964, 132, 6, 8, 58⟩,
  ⟨964, 256, 6, 6, 40⟩,
  ⟨964, 260, 6, 6, 58⟩,
  ⟨964, 320, 6, 8, 60⟩,
  ⟨964, 324, 6, 8, 68⟩,
  ⟨964, 512, 6, 8, 38⟩,
  ⟨964, 516, 6, 8, 58⟩,
  ⟨964, 576, 6, 8, 58⟩,
  ⟨964, 580, 6, 8, 68⟩,
  ⟨964, 640, 6, 8, 58⟩,
  ⟨964, 644, 6, 10, 68⟩,
  ⟨964, 768, 6, 8, 58⟩,
  ⟨964, 772, 6, 8, 66⟩,
  ⟨964, 832, 6, 8, 70⟩,
  ⟨964, 836, 6, 10, 68⟩,
  ⟨965, 1, 6, 4, 42⟩,
  ⟨965, 4, 6, 4, 40⟩,
  ⟨965, 5, 6, 6, 66⟩,
  ⟨965, 64, 6, 6, 42⟩,
  ⟨965, 65, 6, 6, 66⟩,
  ⟨965, 68, 6, 6, 66⟩,
  ⟨965, 69, 6, 6, 80⟩,
  ⟨965, 128, 6, 6, 42⟩,
  ⟨965, 129, 6, 6, 68⟩,
  ⟨965, 132, 6, 6, 66⟩,
  ⟨965, 133, 6, 8, 82⟩,
  ⟨965, 256, 6, 6, 42⟩,
  ⟨965, 260, 6, 6, 66⟩,
  ⟨965, 320, 6, 8, 68⟩,
  ⟨965, 324, 6, 8, 82⟩,
  ⟨965, 512, 6, 6, 42⟩,
  ⟨965, 513, 6, 6, 68⟩,
  ⟨965, 516, 6, 6, 66⟩,
  ⟨965, 517, 6, 8, 82⟩,
  ⟨965, 576, 6, 8, 68⟩,
  ⟨965, 577, 6, 8, 82⟩,
  ⟨965, 580, 6, 8, 82⟩,
  ⟨965, 581, 6, 8, 86⟩,
  ⟨965, 640, 4, 8, 68⟩,
  ⟨965, 641, 4, 8, 80⟩,
  ⟨965, 644, 4, 8, 80⟩,
  ⟨965, 645, 4, 8, 88⟩,
  ⟨965, 768, 4, 8, 68⟩,
  ⟨965, 772, 4, 8, 80⟩,
  ⟨965, 832, 4, 8, 80⟩,
  ⟨965, 836, 4, 8, 86⟩,
  ⟨966, 2, 6, 4, 40⟩,
  ⟨966, 4, 6, 6, 40⟩,
  ⟨966, 64, 6, 6, 40⟩,
  ⟨966, 66, 6, 6, 64⟩,
  ⟨966, 68, 6, 6, 66⟩,
  ⟨966, 128, 6, 6, 40⟩,
  ⟨966, 130, 6, 6, 66⟩,
  ⟨966, 132, 6, 8, 66⟩,
  ⟨966, 256, 6, 4, 40⟩,
  ⟨966, 258, 6, 6, 66⟩,
  ⟨966, 260, 6, 6, 64⟩,
  ⟨966, 320, 6, 6, 64⟩,
  ⟨966, 322, 6, 6, 82⟩,
  ⟨966, 324, 6, 6, 80⟩,
  ⟨966, 512, 6, 6, 40⟩,
  ⟨966, 514, 6, 6, 66⟩,
  ⟨966, 516, 6, 8, 66⟩,
  ⟨966, 576, 6, 8, 66⟩,
  ⟨966, 578, 4, 8, 78⟩,
  ⟨966, 580, 4, 8, 78⟩,
  ⟨966, 640, 4, 8, 62⟩,
  ⟨966, 642, 4, 8, 74⟩,
  ⟨966, 644, 4, 8, 74⟩,
  ⟨966, 768, 6, 6, 66⟩,
  ⟨966, 770, 4, 8, 82⟩,
  ⟨966, 772, 4, 8, 78⟩,
  ⟨966, 832, 4, 8, 78⟩,
  ⟨966, 834, 4, 8, 86⟩,
  ⟨966, 836, 4, 8, 82⟩]

theorem erdos1011PriceS10A5L9Range964Keys : erdos1011PriceS10A5L9Range964Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range964Domain 964 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range964Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range964Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range964 {R J : Nat}
    (hR : 964 ≤ R ∧ R < 967) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range964Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range964Keys erdos1011PriceS10A5L9Range964Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range964
