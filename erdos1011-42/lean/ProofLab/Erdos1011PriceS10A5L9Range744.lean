import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range744Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range744Table : List Erdos1011PriceWitness := [
  ⟨744, 8, 8, 4, 38⟩,
  ⟨744, 32, 8, 6, 38⟩,
  ⟨744, 40, 8, 6, 62⟩,
  ⟨744, 64, 6, 8, 40⟩,
  ⟨744, 72, 6, 8, 60⟩,
  ⟨744, 128, 8, 6, 40⟩,
  ⟨744, 136, 6, 6, 62⟩,
  ⟨744, 160, 6, 6, 64⟩,
  ⟨744, 168, 6, 8, 72⟩,
  ⟨744, 512, 6, 8, 40⟩,
  ⟨744, 520, 6, 8, 60⟩,
  ⟨744, 544, 6, 8, 60⟩,
  ⟨744, 552, 6, 8, 70⟩,
  ⟨744, 576, 6, 10, 58⟩,
  ⟨744, 584, 6, 10, 68⟩,
  ⟨744, 640, 6, 8, 60⟩,
  ⟨744, 648, 6, 8, 68⟩,
  ⟨744, 672, 6, 8, 70⟩,
  ⟨744, 680, 6, 10, 70⟩,
  ⟨745, 1, 6, 4, 44⟩,
  ⟨745, 8, 6, 4, 44⟩,
  ⟨745, 9, 6, 4, 68⟩,
  ⟨745, 32, 6, 6, 44⟩,
  ⟨745, 33, 6, 6, 68⟩,
  ⟨745, 40, 6, 6, 70⟩,
  ⟨745, 41, 6, 6, 82⟩,
  ⟨745, 64, 6, 8, 42⟩,
  ⟨745, 65, 6, 8, 68⟩,
  ⟨745, 72, 6, 8, 68⟩,
  ⟨745, 73, 6, 8, 82⟩,
  ⟨745, 128, 6, 6, 44⟩,
  ⟨745, 129, 6, 6, 70⟩,
  ⟨745, 136, 6, 6, 68⟩,
  ⟨745, 137, 6, 6, 82⟩,
  ⟨745, 160, 6, 6, 68⟩,
  ⟨745, 161, 6, 6, 84⟩,
  ⟨745, 168, 6, 6, 84⟩,
  ⟨745, 169, 6, 8, 88⟩,
  ⟨745, 512, 6, 8, 42⟩,
  ⟨745, 513, 6, 8, 68⟩,
  ⟨745, 520, 6, 8, 68⟩,
  ⟨745, 521, 6, 8, 82⟩,
  ⟨745, 544, 6, 8, 68⟩,
  ⟨745, 545, 6, 8, 82⟩,
  ⟨745, 552, 6, 8, 84⟩,
  ⟨745, 553, 6, 8, 86⟩,
  ⟨745, 576, 4, 8, 64⟩,
  ⟨745, 577, 4, 8, 76⟩,
  ⟨745, 584, 4, 8, 76⟩,
  ⟨745, 585, 4, 8, 80⟩,
  ⟨745, 640, 6, 8, 68⟩,
  ⟨745, 641, 6, 8, 84⟩,
  ⟨745, 648, 6, 8, 82⟩,
  ⟨745, 649, 6, 8, 86⟩,
  ⟨745, 672, 4, 8, 82⟩,
  ⟨745, 673, 4, 8, 88⟩,
  ⟨745, 680, 4, 8, 88⟩,
  ⟨745, 681, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range744Keys : erdos1011PriceS10A5L9Range744Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range744Domain 744 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range744Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range744Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range744 {R J : Nat}
    (hR : 744 ≤ R ∧ R < 746) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range744Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range744Keys erdos1011PriceS10A5L9Range744Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range744
