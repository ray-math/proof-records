import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range911Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range911Table : List Erdos1011PriceWitness := [
  ⟨911, 1, 4, 4, 38⟩,
  ⟨911, 2, 4, 4, 38⟩,
  ⟨911, 4, 4, 4, 38⟩,
  ⟨911, 5, 4, 6, 60⟩,
  ⟨911, 8, 4, 4, 38⟩,
  ⟨911, 9, 4, 6, 60⟩,
  ⟨911, 10, 4, 6, 60⟩,
  ⟨911, 128, 4, 4, 38⟩,
  ⟨911, 129, 4, 6, 60⟩,
  ⟨911, 130, 4, 6, 60⟩,
  ⟨911, 132, 4, 6, 60⟩,
  ⟨911, 133, 4, 6, 78⟩,
  ⟨911, 136, 4, 4, 60⟩,
  ⟨911, 137, 4, 6, 76⟩,
  ⟨911, 138, 4, 6, 76⟩,
  ⟨911, 256, 4, 4, 38⟩,
  ⟨911, 258, 4, 6, 60⟩,
  ⟨911, 260, 4, 6, 60⟩,
  ⟨911, 264, 4, 6, 60⟩,
  ⟨911, 266, 4, 6, 78⟩,
  ⟨911, 512, 4, 4, 38⟩,
  ⟨911, 513, 4, 6, 60⟩,
  ⟨911, 514, 4, 6, 60⟩,
  ⟨911, 516, 4, 6, 60⟩,
  ⟨911, 517, 4, 8, 78⟩,
  ⟨911, 520, 4, 6, 60⟩,
  ⟨911, 521, 4, 6, 78⟩,
  ⟨911, 522, 4, 6, 78⟩,
  ⟨911, 640, 4, 6, 60⟩,
  ⟨911, 641, 4, 6, 78⟩,
  ⟨911, 642, 4, 6, 78⟩,
  ⟨911, 644, 4, 6, 78⟩,
  ⟨911, 645, 3, 8, 90⟩,
  ⟨911, 648, 4, 6, 76⟩,
  ⟨911, 649, 4, 8, 88⟩,
  ⟨911, 650, 4, 8, 88⟩,
  ⟨911, 768, 4, 6, 60⟩,
  ⟨911, 770, 4, 8, 78⟩,
  ⟨911, 772, 3, 8, 78⟩,
  ⟨911, 776, 4, 6, 78⟩,
  ⟨911, 778, 3, 8, 90⟩,
  ⟨912, 16, 8, 6, 32⟩,
  ⟨912, 128, 8, 8, 32⟩,
  ⟨912, 144, 8, 8, 48⟩,
  ⟨912, 256, 8, 8, 32⟩,
  ⟨912, 272, 8, 8, 48⟩,
  ⟨912, 512, 8, 8, 32⟩,
  ⟨912, 528, 8, 8, 50⟩,
  ⟨912, 640, 6, 10, 50⟩,
  ⟨912, 656, 6, 10, 52⟩,
  ⟨912, 768, 6, 8, 52⟩,
  ⟨912, 784, 6, 10, 54⟩,
  ⟨913, 1, 8, 6, 38⟩,
  ⟨913, 16, 8, 6, 38⟩,
  ⟨913, 17, 6, 6, 60⟩,
  ⟨913, 128, 6, 6, 40⟩,
  ⟨913, 129, 6, 8, 60⟩,
  ⟨913, 144, 6, 6, 58⟩,
  ⟨913, 145, 6, 8, 68⟩,
  ⟨913, 256, 6, 8, 38⟩,
  ⟨913, 272, 6, 8, 58⟩,
  ⟨913, 512, 6, 8, 38⟩,
  ⟨913, 513, 6, 8, 58⟩,
  ⟨913, 528, 6, 8, 58⟩,
  ⟨913, 529, 6, 8, 68⟩,
  ⟨913, 640, 6, 8, 58⟩,
  ⟨913, 641, 6, 8, 70⟩,
  ⟨913, 656, 6, 8, 66⟩,
  ⟨913, 657, 6, 10, 68⟩,
  ⟨913, 768, 6, 8, 58⟩,
  ⟨913, 784, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range911Keys : erdos1011PriceS10A5L9Range911Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range911Domain 911 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range911Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range911Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range911 {R J : Nat}
    (hR : 911 ≤ R ∧ R < 914) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range911Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range911Keys erdos1011PriceS10A5L9Range911Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range911
