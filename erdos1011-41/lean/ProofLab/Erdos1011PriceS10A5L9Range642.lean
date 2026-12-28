import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range642Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range642Table : List Erdos1011PriceWitness := [
  ⟨642, 2, 8, 8, 28⟩,
  ⟨642, 128, 8, 8, 28⟩,
  ⟨642, 130, 8, 8, 36⟩,
  ⟨642, 512, 8, 10, 26⟩,
  ⟨642, 514, 8, 10, 36⟩,
  ⟨642, 640, 8, 10, 36⟩,
  ⟨642, 642, 0, 10, 30⟩,
  ⟨643, 1, 8, 6, 34⟩,
  ⟨643, 2, 8, 8, 34⟩,
  ⟨643, 128, 8, 6, 32⟩,
  ⟨643, 129, 8, 8, 50⟩,
  ⟨643, 130, 8, 8, 50⟩,
  ⟨643, 512, 8, 8, 34⟩,
  ⟨643, 513, 6, 8, 50⟩,
  ⟨643, 514, 6, 10, 46⟩,
  ⟨643, 640, 6, 8, 50⟩,
  ⟨643, 641, 6, 10, 54⟩,
  ⟨643, 642, 6, 10, 50⟩,
  ⟨644, 4, 10, 8, 28⟩,
  ⟨644, 128, 10, 8, 28⟩,
  ⟨644, 132, 10, 8, 36⟩,
  ⟨644, 512, 8, 10, 26⟩,
  ⟨644, 516, 6, 10, 36⟩,
  ⟨644, 640, 6, 10, 36⟩,
  ⟨644, 644, 0, 10, 30⟩,
  ⟨645, 1, 8, 6, 36⟩,
  ⟨645, 4, 8, 6, 38⟩,
  ⟨645, 5, 8, 6, 54⟩,
  ⟨645, 128, 8, 6, 38⟩,
  ⟨645, 129, 8, 6, 54⟩,
  ⟨645, 132, 8, 6, 54⟩,
  ⟨645, 133, 8, 8, 54⟩,
  ⟨645, 512, 6, 10, 32⟩,
  ⟨645, 513, 6, 10, 48⟩,
  ⟨645, 516, 6, 10, 46⟩,
  ⟨645, 517, 6, 10, 50⟩,
  ⟨645, 640, 6, 10, 46⟩,
  ⟨645, 641, 6, 10, 50⟩,
  ⟨645, 644, 4, 10, 48⟩,
  ⟨645, 645, 0, 10, 40⟩,
  ⟨646, 2, 8, 8, 32⟩,
  ⟨646, 4, 8, 8, 32⟩,
  ⟨646, 128, 8, 6, 32⟩,
  ⟨646, 130, 8, 8, 48⟩,
  ⟨646, 132, 8, 8, 48⟩,
  ⟨646, 512, 8, 8, 32⟩,
  ⟨646, 514, 6, 10, 50⟩,
  ⟨646, 516, 6, 8, 52⟩,
  ⟨646, 640, 8, 8, 50⟩,
  ⟨646, 642, 6, 10, 52⟩,
  ⟨646, 644, 6, 10, 54⟩,
  ⟨647, 1, 8, 6, 38⟩,
  ⟨647, 2, 6, 8, 40⟩,
  ⟨647, 4, 8, 6, 40⟩,
  ⟨647, 5, 6, 6, 64⟩,
  ⟨647, 128, 8, 4, 38⟩,
  ⟨647, 129, 8, 6, 62⟩,
  ⟨647, 130, 6, 8, 60⟩,
  ⟨647, 132, 6, 6, 62⟩,
  ⟨647, 133, 6, 8, 72⟩,
  ⟨647, 512, 6, 8, 40⟩,
  ⟨647, 513, 6, 8, 60⟩,
  ⟨647, 514, 6, 10, 58⟩,
  ⟨647, 516, 6, 8, 60⟩,
  ⟨647, 517, 6, 8, 70⟩,
  ⟨647, 640, 6, 8, 60⟩,
  ⟨647, 641, 6, 8, 70⟩,
  ⟨647, 642, 6, 10, 68⟩,
  ⟨647, 644, 6, 8, 68⟩,
  ⟨647, 645, 6, 10, 70⟩,
  ⟨648, 8, 10, 8, 28⟩,
  ⟨648, 128, 10, 8, 28⟩,
  ⟨648, 136, 10, 8, 36⟩,
  ⟨648, 512, 8, 10, 26⟩,
  ⟨648, 520, 6, 10, 36⟩,
  ⟨648, 640, 6, 10, 36⟩,
  ⟨648, 648, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range642Keys : erdos1011PriceS10A5L9Range642Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range642Domain 642 7 := by decide +kernel

theorem erdos1011PriceS10A5L9Range642Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range642Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range642 {R J : Nat}
    (hR : 642 ≤ R ∧ R < 649) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range642Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range642Keys erdos1011PriceS10A5L9Range642Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range642
