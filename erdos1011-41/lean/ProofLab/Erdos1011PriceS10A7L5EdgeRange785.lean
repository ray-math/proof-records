import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange785Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange785Table : List Erdos1011PriceWitness := [
  ⟨785, 1, 10, 10, 44⟩,
  ⟨785, 16, 10, 10, 44⟩,
  ⟨785, 256, 10, 10, 44⟩,
  ⟨785, 257, 10, 12, 66⟩,
  ⟨785, 272, 10, 12, 66⟩,
  ⟨785, 512, 10, 10, 44⟩,
  ⟨785, 513, 10, 12, 66⟩,
  ⟨785, 528, 10, 12, 66⟩,
  ⟨785, 768, 8, 12, 66⟩,
  ⟨785, 769, 8, 12, 70⟩,
  ⟨785, 784, 8, 12, 70⟩,
  ⟨786, 2, 10, 8, 48⟩,
  ⟨786, 16, 10, 8, 48⟩,
  ⟨786, 18, 10, 10, 68⟩,
  ⟨786, 256, 10, 12, 46⟩,
  ⟨786, 258, 10, 12, 68⟩,
  ⟨786, 272, 10, 12, 68⟩,
  ⟨786, 274, 10, 12, 70⟩,
  ⟨786, 512, 10, 12, 46⟩,
  ⟨786, 514, 10, 12, 68⟩,
  ⟨786, 528, 10, 12, 68⟩,
  ⟨786, 530, 10, 12, 70⟩,
  ⟨786, 768, 8, 12, 64⟩,
  ⟨786, 770, 8, 12, 68⟩,
  ⟨786, 784, 8, 12, 68⟩,
  ⟨786, 786, 0, 14, 56⟩,
  ⟨787, 1, 10, 10, 50⟩,
  ⟨787, 2, 10, 8, 50⟩,
  ⟨787, 16, 10, 8, 50⟩,
  ⟨787, 18, 8, 10, 80⟩,
  ⟨787, 256, 10, 10, 50⟩,
  ⟨787, 257, 8, 10, 80⟩,
  ⟨787, 258, 8, 10, 80⟩,
  ⟨787, 272, 8, 10, 80⟩,
  ⟨787, 274, 8, 10, 92⟩,
  ⟨787, 512, 10, 10, 50⟩,
  ⟨787, 513, 8, 10, 80⟩,
  ⟨787, 514, 8, 10, 80⟩,
  ⟨787, 528, 8, 10, 80⟩,
  ⟨787, 530, 8, 10, 92⟩,
  ⟨787, 768, 8, 10, 80⟩,
  ⟨787, 769, 8, 12, 92⟩,
  ⟨787, 770, 8, 12, 92⟩,
  ⟨787, 784, 8, 12, 92⟩,
  ⟨787, 786, 8, 12, 90⟩,
  ⟨788, 4, 10, 8, 48⟩,
  ⟨788, 16, 10, 8, 48⟩,
  ⟨788, 20, 10, 10, 68⟩,
  ⟨788, 256, 10, 12, 46⟩,
  ⟨788, 260, 10, 12, 68⟩,
  ⟨788, 272, 10, 12, 68⟩,
  ⟨788, 276, 10, 12, 70⟩,
  ⟨788, 512, 10, 12, 46⟩,
  ⟨788, 516, 10, 12, 68⟩,
  ⟨788, 528, 10, 12, 68⟩,
  ⟨788, 532, 10, 12, 70⟩,
  ⟨788, 768, 8, 12, 64⟩,
  ⟨788, 772, 8, 12, 68⟩,
  ⟨788, 784, 8, 12, 68⟩,
  ⟨788, 788, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange785Keys : erdos1011PriceS10A7L5EdgeRange785Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange785Domain 785 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange785Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange785Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange785 {R J : Nat}
    (hR : 785 ≤ R ∧ R < 789) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange785Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange785Keys erdos1011PriceS10A7L5EdgeRange785Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange785
