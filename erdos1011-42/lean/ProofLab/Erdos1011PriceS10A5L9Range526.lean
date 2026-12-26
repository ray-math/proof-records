import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range526Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range526Table : List Erdos1011PriceWitness := [
  ⟨526, 2, 8, 6, 32⟩,
  ⟨526, 4, 8, 8, 32⟩,
  ⟨526, 8, 8, 6, 32⟩,
  ⟨526, 10, 8, 8, 48⟩,
  ⟨526, 512, 8, 8, 32⟩,
  ⟨526, 514, 8, 8, 50⟩,
  ⟨526, 516, 6, 10, 48⟩,
  ⟨526, 520, 8, 8, 50⟩,
  ⟨526, 522, 8, 10, 54⟩,
  ⟨527, 1, 6, 6, 36⟩,
  ⟨527, 2, 6, 6, 36⟩,
  ⟨527, 4, 6, 6, 36⟩,
  ⟨527, 5, 6, 8, 56⟩,
  ⟨527, 8, 6, 6, 36⟩,
  ⟨527, 9, 6, 6, 56⟩,
  ⟨527, 10, 6, 8, 56⟩,
  ⟨527, 512, 6, 6, 36⟩,
  ⟨527, 513, 6, 8, 56⟩,
  ⟨527, 514, 6, 8, 56⟩,
  ⟨527, 516, 6, 8, 56⟩,
  ⟨527, 517, 6, 10, 68⟩,
  ⟨527, 520, 6, 8, 56⟩,
  ⟨527, 521, 6, 8, 66⟩,
  ⟨527, 522, 6, 10, 68⟩,
  ⟨528, 16, 10, 8, 18⟩,
  ⟨528, 512, 8, 10, 18⟩,
  ⟨528, 528, 0, 10, 20⟩,
  ⟨529, 1, 10, 8, 28⟩,
  ⟨529, 16, 10, 8, 28⟩,
  ⟨529, 17, 10, 8, 36⟩,
  ⟨529, 512, 8, 10, 26⟩,
  ⟨529, 513, 6, 10, 36⟩,
  ⟨529, 528, 6, 10, 36⟩,
  ⟨529, 529, 0, 10, 30⟩,
  ⟨530, 2, 8, 8, 28⟩,
  ⟨530, 16, 8, 8, 28⟩,
  ⟨530, 18, 8, 8, 36⟩,
  ⟨530, 512, 8, 10, 26⟩,
  ⟨530, 514, 8, 10, 36⟩,
  ⟨530, 528, 8, 10, 36⟩,
  ⟨530, 530, 0, 10, 30⟩,
  ⟨531, 1, 8, 8, 32⟩,
  ⟨531, 2, 8, 8, 32⟩,
  ⟨531, 16, 8, 6, 32⟩,
  ⟨531, 17, 8, 8, 48⟩,
  ⟨531, 18, 8, 8, 48⟩,
  ⟨531, 512, 8, 8, 32⟩,
  ⟨531, 513, 6, 8, 52⟩,
  ⟨531, 514, 6, 10, 50⟩,
  ⟨531, 528, 8, 8, 50⟩,
  ⟨531, 529, 6, 10, 54⟩,
  ⟨531, 530, 6, 10, 52⟩,
  ⟨532, 4, 10, 6, 28⟩,
  ⟨532, 16, 10, 6, 28⟩,
  ⟨532, 20, 10, 8, 36⟩,
  ⟨532, 512, 6, 10, 26⟩,
  ⟨532, 516, 6, 10, 34⟩,
  ⟨532, 528, 6, 10, 34⟩,
  ⟨532, 532, 0, 10, 30⟩,
  ⟨533, 1, 8, 6, 38⟩,
  ⟨533, 4, 8, 6, 36⟩,
  ⟨533, 5, 8, 6, 54⟩,
  ⟨533, 16, 8, 6, 38⟩,
  ⟨533, 17, 8, 6, 54⟩,
  ⟨533, 20, 8, 6, 54⟩,
  ⟨533, 21, 8, 8, 54⟩,
  ⟨533, 512, 6, 10, 32⟩,
  ⟨533, 513, 6, 10, 46⟩,
  ⟨533, 516, 6, 10, 48⟩,
  ⟨533, 517, 6, 10, 50⟩,
  ⟨533, 528, 6, 10, 46⟩,
  ⟨533, 529, 4, 10, 48⟩,
  ⟨533, 532, 6, 10, 50⟩,
  ⟨533, 533, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range526Keys : erdos1011PriceS10A5L9Range526Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range526Domain 526 8 := by decide +kernel

theorem erdos1011PriceS10A5L9Range526Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range526Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range526 {R J : Nat}
    (hR : 526 ≤ R ∧ R < 534) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range526Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range526Keys erdos1011PriceS10A5L9Range526Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range526
