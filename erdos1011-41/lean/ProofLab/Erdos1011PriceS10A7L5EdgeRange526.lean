import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange526Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange526Table : List Erdos1011PriceWitness := [
  ⟨526, 2, 10, 10, 52⟩,
  ⟨526, 4, 10, 12, 50⟩,
  ⟨526, 8, 10, 10, 52⟩,
  ⟨526, 10, 10, 12, 72⟩,
  ⟨526, 512, 10, 12, 50⟩,
  ⟨526, 514, 10, 12, 72⟩,
  ⟨526, 516, 10, 12, 72⟩,
  ⟨526, 520, 10, 12, 72⟩,
  ⟨526, 522, 10, 12, 76⟩,
  ⟨527, 1, 10, 8, 56⟩,
  ⟨527, 2, 10, 10, 56⟩,
  ⟨527, 4, 10, 10, 56⟩,
  ⟨527, 5, 10, 10, 88⟩,
  ⟨527, 8, 10, 8, 56⟩,
  ⟨527, 9, 10, 10, 88⟩,
  ⟨527, 10, 10, 10, 88⟩,
  ⟨527, 512, 10, 10, 56⟩,
  ⟨527, 513, 10, 10, 88⟩,
  ⟨527, 514, 10, 12, 88⟩,
  ⟨527, 516, 10, 12, 88⟩,
  ⟨527, 517, 10, 12, 102⟩,
  ⟨527, 520, 10, 10, 88⟩,
  ⟨527, 521, 10, 12, 102⟩,
  ⟨527, 522, 10, 12, 102⟩,
  ⟨528, 16, 10, 12, 66⟩,
  ⟨528, 512, 10, 14, 28⟩,
  ⟨528, 528, 0, 14, 28⟩,
  ⟨529, 1, 10, 12, 54⟩,
  ⟨529, 16, 10, 12, 54⟩,
  ⟨529, 512, 10, 12, 42⟩,
  ⟨529, 513, 10, 14, 52⟩,
  ⟨529, 528, 10, 14, 52⟩,
  ⟨530, 2, 10, 10, 64⟩,
  ⟨530, 16, 10, 10, 64⟩,
  ⟨530, 18, 10, 12, 74⟩,
  ⟨530, 512, 10, 14, 38⟩,
  ⟨530, 514, 10, 14, 50⟩,
  ⟨530, 528, 10, 14, 50⟩,
  ⟨530, 530, 0, 14, 42⟩,
  ⟨531, 1, 10, 12, 50⟩,
  ⟨531, 2, 10, 10, 52⟩,
  ⟨531, 16, 10, 10, 52⟩,
  ⟨531, 18, 10, 12, 72⟩,
  ⟨531, 512, 10, 12, 50⟩,
  ⟨531, 513, 10, 12, 72⟩,
  ⟨531, 514, 10, 12, 72⟩,
  ⟨531, 528, 10, 12, 72⟩,
  ⟨531, 530, 10, 12, 76⟩,
  ⟨532, 4, 10, 10, 64⟩,
  ⟨532, 16, 10, 10, 64⟩,
  ⟨532, 20, 10, 12, 74⟩,
  ⟨532, 512, 10, 14, 38⟩,
  ⟨532, 516, 10, 14, 50⟩,
  ⟨532, 528, 10, 14, 50⟩,
  ⟨532, 532, 0, 14, 42⟩,
  ⟨533, 1, 10, 10, 60⟩,
  ⟨533, 4, 10, 8, 60⟩,
  ⟨533, 5, 10, 10, 82⟩,
  ⟨533, 16, 10, 10, 60⟩,
  ⟨533, 20, 10, 10, 82⟩,
  ⟨533, 512, 10, 12, 48⟩,
  ⟨533, 513, 10, 12, 70⟩,
  ⟨533, 516, 10, 12, 70⟩,
  ⟨533, 517, 10, 12, 74⟩,
  ⟨533, 528, 10, 12, 70⟩,
  ⟨533, 532, 10, 12, 74⟩,
  ⟨534, 2, 10, 10, 60⟩,
  ⟨534, 4, 10, 10, 60⟩,
  ⟨534, 16, 10, 8, 60⟩,
  ⟨534, 18, 10, 10, 82⟩,
  ⟨534, 20, 10, 10, 82⟩,
  ⟨534, 512, 10, 12, 48⟩,
  ⟨534, 514, 10, 12, 70⟩,
  ⟨534, 516, 10, 12, 70⟩,
  ⟨534, 528, 10, 12, 70⟩,
  ⟨534, 530, 10, 12, 74⟩,
  ⟨534, 532, 10, 12, 74⟩]

theorem erdos1011PriceS10A7L5EdgeRange526Keys : erdos1011PriceS10A7L5EdgeRange526Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange526Domain 526 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange526Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange526Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange526 {R J : Nat}
    (hR : 526 ≤ R ∧ R < 535) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange526Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange526Keys erdos1011PriceS10A7L5EdgeRange526Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange526
