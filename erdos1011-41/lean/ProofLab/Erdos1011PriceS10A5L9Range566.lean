import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range566Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range566Table : List Erdos1011PriceWitness := [
  ⟨566, 2, 6, 6, 40⟩,
  ⟨566, 4, 8, 6, 38⟩,
  ⟨566, 16, 8, 6, 38⟩,
  ⟨566, 18, 6, 6, 60⟩,
  ⟨566, 20, 6, 8, 62⟩,
  ⟨566, 32, 6, 6, 40⟩,
  ⟨566, 34, 6, 8, 58⟩,
  ⟨566, 36, 6, 6, 60⟩,
  ⟨566, 512, 6, 8, 36⟩,
  ⟨566, 514, 6, 8, 56⟩,
  ⟨566, 516, 6, 8, 56⟩,
  ⟨566, 528, 6, 8, 56⟩,
  ⟨566, 530, 6, 8, 66⟩,
  ⟨566, 532, 6, 8, 70⟩,
  ⟨566, 544, 6, 8, 56⟩,
  ⟨566, 546, 4, 10, 66⟩,
  ⟨566, 548, 6, 8, 66⟩,
  ⟨567, 1, 6, 6, 40⟩,
  ⟨567, 2, 6, 6, 40⟩,
  ⟨567, 4, 6, 4, 40⟩,
  ⟨567, 5, 6, 6, 64⟩,
  ⟨567, 16, 6, 4, 40⟩,
  ⟨567, 17, 6, 6, 64⟩,
  ⟨567, 18, 6, 6, 66⟩,
  ⟨567, 20, 6, 6, 66⟩,
  ⟨567, 21, 6, 6, 82⟩,
  ⟨567, 32, 6, 6, 40⟩,
  ⟨567, 33, 6, 6, 66⟩,
  ⟨567, 34, 6, 8, 66⟩,
  ⟨567, 36, 6, 6, 64⟩,
  ⟨567, 37, 6, 6, 80⟩,
  ⟨567, 512, 6, 6, 40⟩,
  ⟨567, 513, 6, 8, 66⟩,
  ⟨567, 514, 4, 8, 62⟩,
  ⟨567, 516, 6, 6, 66⟩,
  ⟨567, 517, 4, 8, 78⟩,
  ⟨567, 528, 6, 6, 66⟩,
  ⟨567, 529, 4, 8, 78⟩,
  ⟨567, 530, 4, 8, 74⟩,
  ⟨567, 532, 4, 8, 82⟩,
  ⟨567, 533, 4, 8, 86⟩,
  ⟨567, 544, 6, 8, 66⟩,
  ⟨567, 545, 4, 8, 78⟩,
  ⟨567, 546, 4, 8, 74⟩,
  ⟨567, 548, 4, 8, 78⟩,
  ⟨567, 549, 4, 8, 82⟩,
  ⟨568, 8, 8, 6, 32⟩,
  ⟨568, 16, 8, 8, 32⟩,
  ⟨568, 32, 8, 6, 32⟩,
  ⟨568, 40, 8, 8, 48⟩,
  ⟨568, 512, 8, 8, 32⟩,
  ⟨568, 520, 8, 8, 50⟩,
  ⟨568, 528, 6, 10, 48⟩,
  ⟨568, 544, 8, 8, 50⟩,
  ⟨568, 552, 8, 10, 54⟩,
  ⟨569, 1, 8, 6, 38⟩,
  ⟨569, 8, 6, 6, 40⟩,
  ⟨569, 9, 6, 6, 58⟩,
  ⟨569, 16, 6, 8, 38⟩,
  ⟨569, 17, 6, 8, 58⟩,
  ⟨569, 32, 8, 6, 38⟩,
  ⟨569, 33, 6, 6, 60⟩,
  ⟨569, 40, 6, 8, 60⟩,
  ⟨569, 41, 6, 8, 68⟩,
  ⟨569, 512, 6, 8, 38⟩,
  ⟨569, 513, 6, 8, 58⟩,
  ⟨569, 520, 6, 8, 58⟩,
  ⟨569, 521, 6, 8, 66⟩,
  ⟨569, 528, 6, 8, 58⟩,
  ⟨569, 529, 6, 10, 68⟩,
  ⟨569, 544, 6, 8, 58⟩,
  ⟨569, 545, 6, 8, 68⟩,
  ⟨569, 552, 6, 8, 70⟩,
  ⟨569, 553, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range566Keys : erdos1011PriceS10A5L9Range566Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range566Domain 566 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range566Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range566Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range566 {R J : Nat}
    (hR : 566 ≤ R ∧ R < 570) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range566Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range566Keys erdos1011PriceS10A5L9Range566Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range566
