import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range785Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range785Table : List Erdos1011PriceWitness := [
  ⟨785, 1, 10, 10, 40⟩,
  ⟨785, 16, 10, 10, 40⟩,
  ⟨785, 256, 10, 10, 40⟩,
  ⟨785, 257, 10, 10, 60⟩,
  ⟨785, 272, 10, 10, 60⟩,
  ⟨785, 512, 10, 10, 40⟩,
  ⟨785, 513, 10, 10, 60⟩,
  ⟨785, 528, 10, 10, 60⟩,
  ⟨785, 768, 8, 10, 60⟩,
  ⟨785, 769, 8, 10, 58⟩,
  ⟨785, 784, 8, 10, 58⟩,
  ⟨786, 2, 10, 8, 40⟩,
  ⟨786, 16, 10, 8, 40⟩,
  ⟨786, 18, 10, 10, 60⟩,
  ⟨786, 256, 10, 10, 40⟩,
  ⟨786, 258, 10, 10, 60⟩,
  ⟨786, 272, 10, 10, 60⟩,
  ⟨786, 274, 10, 10, 60⟩,
  ⟨786, 512, 10, 10, 40⟩,
  ⟨786, 514, 10, 10, 60⟩,
  ⟨786, 528, 10, 10, 60⟩,
  ⟨786, 530, 10, 10, 60⟩,
  ⟨786, 768, 8, 10, 56⟩,
  ⟨786, 770, 8, 10, 56⟩,
  ⟨786, 784, 8, 10, 56⟩,
  ⟨786, 786, 0, 10, 40⟩,
  ⟨787, 1, 10, 10, 50⟩,
  ⟨787, 2, 10, 8, 50⟩,
  ⟨787, 16, 10, 8, 50⟩,
  ⟨787, 18, 8, 10, 80⟩,
  ⟨787, 256, 10, 10, 50⟩,
  ⟨787, 257, 8, 10, 76⟩,
  ⟨787, 258, 8, 10, 78⟩,
  ⟨787, 272, 8, 10, 78⟩,
  ⟨787, 274, 8, 10, 86⟩,
  ⟨787, 512, 10, 10, 50⟩,
  ⟨787, 513, 8, 10, 76⟩,
  ⟨787, 514, 8, 10, 78⟩,
  ⟨787, 528, 8, 10, 78⟩,
  ⟨787, 530, 8, 10, 86⟩,
  ⟨787, 768, 8, 10, 76⟩,
  ⟨787, 769, 8, 10, 82⟩,
  ⟨787, 770, 8, 10, 84⟩,
  ⟨787, 784, 8, 10, 84⟩,
  ⟨787, 786, 8, 10, 76⟩,
  ⟨788, 4, 10, 8, 40⟩,
  ⟨788, 16, 10, 8, 40⟩,
  ⟨788, 20, 10, 10, 60⟩,
  ⟨788, 256, 10, 10, 40⟩,
  ⟨788, 260, 10, 10, 60⟩,
  ⟨788, 272, 10, 10, 60⟩,
  ⟨788, 276, 10, 10, 60⟩,
  ⟨788, 512, 10, 10, 40⟩,
  ⟨788, 516, 10, 10, 60⟩,
  ⟨788, 528, 10, 10, 60⟩,
  ⟨788, 532, 10, 10, 60⟩,
  ⟨788, 768, 8, 10, 56⟩,
  ⟨788, 772, 8, 10, 56⟩,
  ⟨788, 784, 8, 10, 56⟩,
  ⟨788, 788, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range785Keys : erdos1011PriceS10A5L5Range785Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range785Domain 785 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range785Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range785Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range785 {R J : Nat}
    (hR : 785 ≤ R ∧ R < 789) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range785Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range785Keys erdos1011PriceS10A5L5Range785Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range785
