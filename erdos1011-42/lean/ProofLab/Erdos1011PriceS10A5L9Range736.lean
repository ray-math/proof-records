import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range736Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range736Table : List Erdos1011PriceWitness := [
  ⟨736, 32, 8, 6, 32⟩,
  ⟨736, 64, 8, 8, 32⟩,
  ⟨736, 128, 8, 6, 32⟩,
  ⟨736, 160, 8, 8, 48⟩,
  ⟨736, 512, 8, 8, 32⟩,
  ⟨736, 544, 8, 8, 50⟩,
  ⟨736, 576, 6, 10, 48⟩,
  ⟨736, 640, 8, 8, 50⟩,
  ⟨736, 672, 8, 10, 54⟩,
  ⟨737, 1, 8, 4, 38⟩,
  ⟨737, 32, 8, 6, 40⟩,
  ⟨737, 33, 6, 6, 62⟩,
  ⟨737, 64, 6, 8, 40⟩,
  ⟨737, 65, 6, 8, 60⟩,
  ⟨737, 128, 8, 6, 38⟩,
  ⟨737, 129, 8, 6, 62⟩,
  ⟨737, 160, 6, 6, 64⟩,
  ⟨737, 161, 6, 8, 72⟩,
  ⟨737, 512, 6, 8, 40⟩,
  ⟨737, 513, 6, 8, 60⟩,
  ⟨737, 544, 6, 8, 60⟩,
  ⟨737, 545, 6, 8, 68⟩,
  ⟨737, 576, 6, 10, 58⟩,
  ⟨737, 577, 6, 10, 68⟩,
  ⟨737, 640, 6, 8, 60⟩,
  ⟨737, 641, 6, 8, 70⟩,
  ⟨737, 672, 6, 8, 70⟩,
  ⟨737, 673, 6, 10, 70⟩,
  ⟨738, 2, 8, 6, 38⟩,
  ⟨738, 32, 8, 6, 38⟩,
  ⟨738, 34, 6, 6, 60⟩,
  ⟨738, 64, 6, 8, 38⟩,
  ⟨738, 66, 6, 8, 58⟩,
  ⟨738, 128, 6, 6, 40⟩,
  ⟨738, 130, 6, 6, 58⟩,
  ⟨738, 160, 6, 8, 60⟩,
  ⟨738, 162, 6, 8, 68⟩,
  ⟨738, 512, 6, 8, 38⟩,
  ⟨738, 514, 6, 8, 58⟩,
  ⟨738, 544, 6, 8, 58⟩,
  ⟨738, 546, 6, 8, 68⟩,
  ⟨738, 576, 6, 8, 58⟩,
  ⟨738, 578, 6, 10, 68⟩,
  ⟨738, 640, 6, 8, 58⟩,
  ⟨738, 642, 6, 8, 66⟩,
  ⟨738, 672, 6, 8, 70⟩,
  ⟨738, 674, 6, 10, 68⟩,
  ⟨739, 1, 6, 4, 40⟩,
  ⟨739, 2, 6, 6, 40⟩,
  ⟨739, 32, 6, 6, 40⟩,
  ⟨739, 33, 6, 6, 64⟩,
  ⟨739, 34, 6, 6, 66⟩,
  ⟨739, 64, 6, 6, 40⟩,
  ⟨739, 65, 6, 6, 66⟩,
  ⟨739, 66, 6, 8, 66⟩,
  ⟨739, 128, 6, 4, 40⟩,
  ⟨739, 129, 6, 6, 66⟩,
  ⟨739, 130, 6, 6, 64⟩,
  ⟨739, 160, 6, 6, 64⟩,
  ⟨739, 161, 6, 6, 82⟩,
  ⟨739, 162, 6, 6, 80⟩,
  ⟨739, 512, 6, 6, 40⟩,
  ⟨739, 513, 6, 6, 66⟩,
  ⟨739, 514, 6, 8, 66⟩,
  ⟨739, 544, 6, 8, 66⟩,
  ⟨739, 545, 4, 8, 78⟩,
  ⟨739, 546, 4, 8, 78⟩,
  ⟨739, 576, 4, 8, 62⟩,
  ⟨739, 577, 4, 8, 74⟩,
  ⟨739, 578, 4, 8, 74⟩,
  ⟨739, 640, 6, 6, 66⟩,
  ⟨739, 641, 4, 8, 82⟩,
  ⟨739, 642, 4, 8, 78⟩,
  ⟨739, 672, 4, 8, 78⟩,
  ⟨739, 673, 4, 8, 86⟩,
  ⟨739, 674, 4, 8, 82⟩]

theorem erdos1011PriceS10A5L9Range736Keys : erdos1011PriceS10A5L9Range736Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range736Domain 736 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range736Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range736Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range736 {R J : Nat}
    (hR : 736 ≤ R ∧ R < 740) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range736Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range736Keys erdos1011PriceS10A5L9Range736Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range736
